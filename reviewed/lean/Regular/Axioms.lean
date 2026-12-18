import Projection
import Character
import Binary
import Circuit
import Host
import Rigidity
import Component
import Switch
import Threshold
import Many
import Walsh
import Orbits
import Local
import Repair
import Incidence
import HostInjection
import AutCount
import NormalizedSwitch

#print axioms SRGAudit.total_nsmul
#print axioms SRGAudit.push_row
#print axioms SRGAudit.parity_smul
#print axioms SRGAudit.project
#print axioms SRGAudit.parity_symm
#print axioms SRGAudit.parity_zero
#print axioms SRGAudit.pull
#print axioms SRGAudit.pull_parity
#print axioms SRGAudit.recover_valid
#print axioms SRGAudit.Pairing.sq
#print axioms SRGAudit.Pairing.add_left
#print axioms SRGAudit.Pairing.ortho
#print axioms SRGAudit.Pairing.orthogonal
#print axioms SRGAudit.Pairing.chi_nsmul
#print axioms SRGAudit.Pairing.chi_sum
#print axioms SRGAudit.Pairing.rows
#print axioms SRGAudit.Pairing.gram
#print axioms SRGAudit.ch_add
#print axioms SRGAudit.order
#print axioms SRGAudit.unit_sum
#print axioms SRGAudit.circuit
#print axioms SRGAudit.label_distinct
#print axioms SRGAudit.params
#print axioms SRGAudit.host_parameters
#print axioms SRGAudit.hit_rigidity
#print axioms SRGAudit.hit_iff
#print axioms SRGAudit.isolate_component
#print axioms SRGAudit.fibre_sum
#print axioms SRGAudit.evaluate
#print axioms SRGAudit.flip_phase
#print axioms SRGAudit.sign_of_parity
#print axioms SRGAudit.switch
#print axioms SRGAudit.one_switch
#print axioms SRGAudit.smaller
#print axioms SRGAudit.copies_pos_iff
#print axioms SRGAudit.entry_iff
#print axioms SRGAudit.quiet_phase
#print axioms SRGAudit.many
#print axioms SRGAudit.signed_many
#print axioms SRGAudit.Walsh.local_ortho
#print axioms SRGAudit.Walsh.ortho
#print axioms SRGAudit.Walsh.inverse
#print axioms SRGAudit.Walsh.injective
#print axioms SRGAudit.Walsh.scale
#print axioms SRGAudit.Walsh.square
#print axioms SRGAudit.Walsh.double
#print axioms SRGAudit.Walsh.realized
#print axioms SRGAudit.Avoidance.nn
#print axioms SRGAudit.Avoidance.mono
#print axioms SRGAudit.Avoidance.union_bound
#print axioms SRGAudit.Avoidance.conditional
#print axioms SRGAudit.Avoidance.avoid
#print axioms SRGAudit.Avoidance.decode_row
#print axioms SRGAudit.Avoidance.repair_count
#print axioms SRGAudit.Avoidance.avoid_by_repairs
#print axioms SRGAudit.Avoidance.incidence_cost
#print axioms SRGAudit.Avoidance.row_isolation
#print axioms SRGAudit.collision_identity
#print axioms SRGAudit.shifted_separation
#print axioms SRGAudit.projected_character
#print axioms SRGAudit.injected_collision_zero
#print axioms SRGAudit.collision_cancel
#print axioms SRGAudit.collide_hit
#print axioms SRGAudit.collision_flip
#print axioms SRGAudit.collision_lists
#print axioms SRGAudit.signed_many_injective
#print axioms SRGAudit.mem_isos
#print axioms SRGAudit.aut_pos
#print axioms SRGAudit.iso_aut
#print axioms SRGAudit.push_iso
#print axioms SRGAudit.exact_image
#print axioms SRGAudit.copies_isos
#print axioms SRGAudit.copies_aut
#print axioms SRGAudit.edgeSum_eq
#print axioms SRGAudit.normalize_list
#print axioms SRGAudit.normalized_switch
#print axioms SRGAudit.smaller_edges
#print axioms SRGAudit.signs_square
#print axioms SRGAudit.switched_parameters
