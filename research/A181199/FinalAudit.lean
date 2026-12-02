import A181199Proof
import A181199Direct
#print axioms A181199.Proof.three_rows
#print axioms A181199.Proof.mixed_heights
#print axioms A181199.Proof.recurrence
#print axioms A181199.Proof.recurrence_four_widths
example : type_of% @OMA.S_oeis_a181199.main := A181199.Proof.recurrence
example : OMA.R_oeis_a181199_R1.H2 := A181199.Proof.mixed_heights
