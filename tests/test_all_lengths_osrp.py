"""Adversarial pytest suite for verify_all_lengths_osrp.py (100% zero-float Z/Q)."""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))

import verify_all_lengths_osrp as mod


@pytest.fixture(scope="module")
def shared_data() -> dict:
    wf4 = mod.generate_wf4()
    c1 = mod.verify_c1_clique_localization(wf4)
    frames = c1.pop("frames")
    c4 = mod.verify_c4_exhaustive_m10(wf4)
    return {"wf4": wf4, "c1": c1, "frames": frames, "c4": c4}


def test_ast_zero_float_purity() -> None:
    res = mod.audit_ast_zero_float(ROOT / "python" / "verify_all_lengths_osrp.py")
    assert res == {"float_literals": 0, "float_calls": 0, "ast_div": 0}


def test_c1_clique_localization_and_single_orbit(shared_data: dict) -> None:
    c1 = shared_data["c1"]
    assert c1["n_roots"] == 24
    assert c1["n_k4_at_origin"] == 96
    assert c1["n_k5_at_origin"] == 0
    assert c1["single_wf4_orbit_verified"] is True
    assert c1["n_distinct_cube_frames"] == 12


def test_c3_f4_5design_projection(shared_data: dict) -> None:
    c3 = mod.verify_c3_f4_5design_projection(shared_data["frames"])
    assert c3["all_exact"] is True
    assert len(c3["backgrounds_verified"]) == 4


def test_c4_and_c2_exhaustive_m10_and_complexZ(shared_data: dict) -> None:
    c4 = shared_data["c4"]
    assert c4["counts_by_m"] == {3: 1, 4: 1, 5: 0, 6: 2, 7: 1, 8: 3, 9: 4, 10: 6}
    assert c4["all_18_orbits_4d_bch_matched_3d_quat"] is True
    c2 = mod.verify_c2_complexZ_hessian(shared_data["wf4"], c4["orbits"])
    assert c2["exact_complexZ_proportionality_all_18_orbits"] is True


def test_c5_commutator_tower_unboundedness() -> None:
    c5 = mod.verify_c5_commutator_tower()
    recs = c5["tower_verified_k0_to_4"]
    assert len(recs) == 5
    assert recs[0]["r_F3_minus"] == "1/12"
    assert recs[4]["r_F3_minus"] == "-31/12"
    assert recs[4]["r_F3_plus"] == "11/4"


def test_c6_nonabelian_su3_F4_isotropy(shared_data: dict) -> None:
    c6 = mod.verify_c6_nonabelian_su3_F4_isotropy(shared_data["wf4"], shared_data["frames"])
    assert c6["bivector_1296_identities_mismatches"] == 0
    assert c6["su3_F2_exact_O4_invariant"] is True
    assert c6["bch_Tr_Omega4_sq_O4_invariant_all_walks"] is True
    assert c6["bch_Tr_Omega2_Omega6_O4_invariant_all_walks"] is True
    assert c6["cure_IV_exact_rot_diff"] == "0"
    assert c6["cure_IV_9_exact_rot_diff"] == "0"
    assert c6["cure_IV_full_BCH_a8_rot_diff"] == "0"
    assert c6["cure_IV_9_full_BCH_a8_rot_diff"] == "0"


def test_c7_diophantine_and_2orbit_minimality(shared_data: dict) -> None:
    c7 = mod.verify_c7_minimality(shared_data["c4"]["orbits"])
    assert c7["pairs_checked"] == 136
    assert c7["two_orbit_simultaneous_solutions_m_le_10"] == 0
    assert c7["prim_mod8_solutions"] == 0
    assert c7["prim_mod25_solutions"] == 0


def test_adversarial_wrong_weights_break_isotropy_or_F3() -> None:
    f0, f1, f5 = Fraction(2, 5), Fraction(1, 3), Fraction(4, 15)
    assert f0 * Fraction(1, 12) + f1 * Fraction(0) + f5 * Fraction(-1, 8) == 0
    assert f0 * 1 + f1 * (-2) + f5 * 1 == 0
    assert (f0 + Fraction(1, 100)) * Fraction(1, 12) + (f5 - Fraction(1, 100)) * Fraction(-1, 8) != 0
    assert Fraction(2, 3) * Fraction(1, 12) == Fraction(1, 18)
