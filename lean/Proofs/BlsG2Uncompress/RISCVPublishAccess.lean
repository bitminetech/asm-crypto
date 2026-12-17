import Proofs.BlsG2Uncompress.RISCVPublish

set_option maxRecDepth 24000
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.Baseline (Region)

theorem finite_window (memory : CallerMemory s) {p : Addr}
    (lo : ((finiteEntry s).reg 2#5).toNat ≤ p.toNat)
    (hi : p.toNat < ((finiteEntry s).reg 2#5).toNat + 512) :
    (callerStack s).Contains p := by
  have room := memory.room
  rw [finite_entry_stack_base memory] at lo hi
  change (callerStack s).base.toNat ≤ p.toNat ∧ p.toNat < (callerStack s).base.toNat + 1936
  rw [caller_stack_base memory]
  omega

theorem stack_output_disjoint (memory : CallerMemory s) {p : Addr}
    (lo : ((finiteEntry s).reg 2#5).toNat ≤ p.toNat)
    (hi : p.toNat < ((finiteEntry s).reg 2#5).toNat + 512) :
    ¬(callerOutput s).Contains p :=
  fun dest => memory.stackOutput p ⟨finite_window memory lo hi, dest⟩

theorem finite_window_read (memory : CallerMemory s) (off : Nat) (fits : off + 8 ≤ 512)
    (aligned : off % 8 = 0) :
    (Access.read ((finiteEntry s).reg 2#5 + BitVec.ofNat 64 off) .double).permitted (finiteEntry s).mem = true := by
  have addr : (finiteEntry s).reg 2#5 = (callerStack s).base + BitVec.ofNat 64 1424 := by
    rw [(finite_entry_state s).1]
    change s.reg 2#5 - 512#64 = s.reg 2#5 - 1936#64 + 1424#64
    bv_omega
  rw [(finite_entry_state s).2.2.2.2, addr, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply capture_carries_access
  exact read_region s.mem (callerStack s) (caller_stack_valid memory) memory.readStack .double (1424 + off)
    (by change 1424 + off + 8 ≤ 1936; omega) (caller_stack_aligned memory)
    (by change (1424 + off) % 8 = 0; omega)

theorem publish_access (memory : CallerMemory s) (write : OutputWritable s) :
    PublishAccess (finiteEntry s) := by
  have ptr := (finite_entry_state s).2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have upper := (caller_limits memory).above
    change ((finiteEntry s).reg 2#5).toNat + 288 ≤ 2^64
    omega
  · rw [ptr]; exact memory.outputValid
  · rw [ptr]
    intro p pair
    have high : p.toNat < ((finiteEntry s).reg 2#5).toNat + 288 := pair.2.2
    exact stack_output_disjoint memory pair.2.1 (by omega) pair.1
  · intro n hn
    exact finite_window_read memory _ (by omega) (by omega)
  · intro n hn
    rw [ptr, (finite_entry_state s).2.2.2.2]
    apply capture_carries_access
    exact write_region s.mem (callerOutput s) memory.outputValid write .double (8*n)
      (by change 8*n + 8 ≤ 288; omega) memory.outputAlign (by change 8*n % 8 = 0; omega)
  · exact finite_window_read memory 384 (by decide) (by decide)

theorem finite_sign_word (memory : CallerMemory s) :
    (((finiteEntry s).reg 19#5 >>> (5 : Nat)) &&& 1#64) = signWord (callerBytes s)[0] := by
  have access := caller_entry_access memory
  have outside : ¬(captureSavedRegion s).Contains (s.reg 10#5) := by
    simpa only [BitVec.add_zero] using access.inputOutside 0 (by decide)
  rw [(finite_entry_state s).2.2.2.1, (entry_facts s).header, capture_read_outside _ _ access.savedValid outside,
    wire_sign, caller_header]
  unfold signWord
  split <;> rename_i h <;> simp [h]

#print axioms finite_window
#print axioms stack_output_disjoint
#print axioms finite_window_read
#print axioms publish_access
#print axioms finite_sign_word

end Crypto.BlsG2Uncompress.RISCV64
