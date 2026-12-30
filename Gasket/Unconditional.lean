import Gasket.Discharge
import Gasket.CellsFull
import Gasket.CutSets
import Gasket.PiecesFull
import Gasket.BlocksReal
import Gasket.BlocksPoly
import Gasket.HomeoMoebius
import Gasket.Algorithm
import Gasket.ExampleAddresses
import Gasket.Criterion
import Gasket.BlocksRest
import Gasket.BlocksHomeo
import Gasket.BlocksABCMap
import Gasket.BlocksSep
import Gasket.BlocksAddr
import Gasket.BlocksFlip
import Gasket.StepsMore
import Gasket.StepsFinal

/-!
# The theorems of the article without hypotheses from the literature

For every statement `foo` of `ARTICLE-INDEX.md` which has a theorem of the literature as a hypothesis, `Gasket.Full.foo` is the same statement without it. The blocks of the article are treated in the same way.
-/

namespace Gasket

-- Section 2
discharge lemma_2_1 lemma_2_4 lemma_2_7 exists_openCoord exists_discCoord exists_discCoord_ms exists_holCoord_ms
discharge DiscCoord.gam_inj DiscCoord.not_linked Sectors.basin_compl

-- Section 3
discharge theoremA_full theoremA_G theoremA_MS

-- Section 4
discharge sectionFour_G sectionFour_MS theoremB_G theoremB_MS theoremC_G theoremC_MS Sectors.components

-- Section 5
discharge fatou_G theoremC_full_G theoremC_full_MS Sectors.smallP Sectors.shrink model_G model_MS

-- Section 6
discharge lemma_6_1 prop_6_2_G prop_6_2_MS theoremD_a_G theoremD_b_G theoremD_c_G theoremD_G theoremD_MS theoremD_c_MS
discharge corollary_7_7_G corollary_7_7_MS example_6_6_lamstar example_6_6_MS BlocksPieces.cut_pairs

-- Section 7
discharge theoremE_at theoremE_full theoremE_MS critical_angle_rational example_7_2
discharge rigidity_a rigidity_a_conformal rigidity_b rigidity_c_iff exists_kap IsKap.unique
discharge classification_G exists_kappa_G exists_kappa_MS theoremF_b corollary_7_6_generic corollary_7_6_half homeo_moebius

-- Section 8
discharge lemma_8_1 lemma_8_3_a lemma_8_3_b_G prop_8_5_a real_unique real_MS_iff real_angles
discharge theorem_8_7_b theorem_8_7_c theorem_8_7 prop_8_12_values prop_8_12 values_iff prop_8_12_real
discharge BlocksReal.exists_coord BlocksReal.mirror_symmetry BlocksReal.prop_8_5_block1 BlocksReal.rayzero BlocksReal.excluded BlocksReal.prop_8_5_block3 BlocksReal.prop_8_5_block5
discharge BlocksPoly.juliacode BlocksPoly.julia_gasket BlocksPoly.julia_gasket_values BlocksPoly.julia_gasket_real BlocksPoly.theorem_8_7_block2 BlocksPoly.theorem_8_7_block5

-- the blocks of the other sections
discharge BlocksBase.lemma_2_1_block1 BlocksBase.lemma_5_1_block2_3 BlocksBase.cells_small BlocksBase.criterion BlocksBase.lemma_2_1_block2 BlocksBase.ray_curves BlocksBase.lemma_2_7_block1
discharge BlocksBase.lemma_2_7_block2 BlocksBase.lemma_5_1_block1
discharge BlocksSectors.prop_4_2_block2 BlocksSectors.prop_4_2_block5 BlocksSectors.prop_4_2_block6 BlocksSectors.prop_4_2_block7
discharge BlocksABC.rays_not_crossing
discharge BlocksABC.blocks_apply
discharge BlocksSep.lemma_6_1_block4 BlocksSep.lemma_6_1_block5 BlocksSep.lemma_6_1_block6
discharge BlocksFlip.example_6_6_block9 BlocksFlip.example_6_6_block9_each
discharge BlocksRigid.prop_7_5_block7 BlocksRigid.kappa_complete BlocksRigid.theoremF_b_params BlocksRigid.prop_7_5_block1 BlocksRigid.prop_7_5_block3 BlocksRigid.prop_7_5_block4 BlocksRigid.prop_7_5_block4_MS
discharge BlocksHomeo.kappa_half BlocksHomeo.all_count BlocksHomeo.all_generic BlocksHomeo.all_half BlocksHomeo.all_route BlocksHomeo.dense_crit
discharge BlocksHomeo.corollary_7_6_block4_map BlocksHomeo.starts
discharge BlocksRest.Jloc_beta BlocksRest.coordB_infty BlocksRest.moebius_G BlocksRest.theoremD_c_block2_pair_G

-- the steps of the reasons
discharge StepsMore.compl_Bas_conn StepsMore.cell_conn StepsMore.cell_nonempty StepsMore.cell_neighbours StepsMore.ring_conn StepsMore.hole_sub
discharge StepsMore.hole_disj StepsMore.rings_meet StepsMore.Y_succ StepsMore.Y_diff StepsMore.Y_conn StepsMore.holes_small StepsMore.begin_homeo
discharge StepsFinal.begin_homeo' StepsFinal.induced StepsFinal.gyz_all

end Gasket
