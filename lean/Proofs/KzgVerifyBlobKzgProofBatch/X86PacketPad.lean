import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketCopy
import Proofs.KzgVerifyImpl.X86WordReplay
import Proofs.BlsFp12CyclotomicPow.X86Zero

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketPad

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFp12CyclotomicPow.X86_64 (zeroWord zero_word zero_prefix)

open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Dispatch (Placement)
def zeroStart : List Instr :=
  [⟨.lea .q .rcx {base := some .r12, disp := 824#64}, 8⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]
def padCode := zeroStart ++ (List.replicate 6 zeroWord).flatten

def checked (adx : Bool) (p : Placement) := Block.checkSequence (Calls.bytes adx p) 2198 padCode

theorem pad_checked (adx : Bool) {p : Placement} (placed : p ∈ Calls.profiles adx) :
    checked adx p = true := by
  have all : (Calls.profiles adx).all (checked adx) = true := by cases adx <;> decide +kernel
  exact List.all_eq_true.mp all p placed

theorem zero_start (s : Cpu) (live : s.ms = none) :
    let out := execute (zeroStart) s
    out.regs.get .rcx = s.regs.get .r12 + (824#64) ∧ out.regs.get .rax = 0#64 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 10#64 := by
  let mid := {s with regs := s.regs.set .rcx (s.regs.get .r12 + (824#64)), rip := s.rip + 8#64}
  have prepare : step ⟨.lea .q .rcx {base := some .r12, disp := (824#64)}, 8⟩ s = mid :=
    Crypto.BlsFp2Neg.X86_64.lea_reg s .rcx .r12 (824#64) 8 live
  have ready : mid.ms = none := live
  simp only [zeroStart, execute, List.foldl_cons, List.foldl_nil, prepare,
    Crypto.HMACSHA256.X86_64.xor_accumulator _ ready]
  simp (config := {decide := true}) [Cpu.undefBit, mid, Regs.get_set_ne, BitVec.add_assoc, live]

private theorem zeros_register (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0#64)
    (n : Nat) (r : GPR) (different : r ≠ .rcx) :
    (execute (List.replicate n zeroWord).flatten s).regs.get r = s.regs.get r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    let mid := execute (List.replicate n zeroWord).flatten s
    have earlier := zero_prefix s live zero n
    change (execute zeroWord mid).regs.get r = _
    rw [zero_word mid earlier.2.2.2.1 earlier.2.2.1]
    simpa [Regs.get_set_ne, different, Ne.symm different] using ih

private theorem zero_start_keeps (s : Cpu) (live : s.ms = none) (r : GPR) (ax : r ≠ .rax) (cx : r ≠ .rcx) :
    (execute (zeroStart) s).regs.get r = s.regs.get r := by
  let mid := {s with regs := s.regs.set .rcx (s.regs.get .r12 + (824#64)), rip := s.rip + 8#64}
  have prepare : step ⟨.lea .q .rcx {base := some .r12, disp := (824#64)}, 8⟩ s = mid :=
    Crypto.BlsFp2Neg.X86_64.lea_reg s .rcx .r12 (824#64) 8 live
  simp only [zeroStart, execute, List.foldl_cons, List.foldl_nil, prepare,
    Crypto.HMACSHA256.X86_64.xor_accumulator _ (show mid.ms = none from live)]
  simp [mid, Regs.get_set_ne, Ne.symm ax, Ne.symm cx]


theorem pad_effect (s : Cpu) (live : s.ms = none) :
    let out := execute (padCode) s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .r12 + 824#64) (fun _ => 0#64) 6 ∧
    out.ms = none ∧ out.rip = s.rip + 52#64 ∧
    ∀ r : GPR, r ≠ .rax → r ≠ .rcx → out.regs.get r = s.regs.get r := by
  unfold padCode
  rw [execute_append]
  obtain ⟨ptr, z, m, l, pc⟩ := zero_start s live
  have h := zero_prefix _ l z 6
  refine ⟨h.1.trans ?_,h.2.2.2.1,h.2.2.2.2.trans ?_,fun r ax cx => ?_⟩
  · rw [ptr,m]
  · rw [pc, BitVec.add_assoc]; rfl
  · exact (zeros_register _ l z 6 r cx).trans (zero_start_keeps s live r ax cx)

#print axioms pad_checked
#print axioms zero_start
#print axioms pad_effect

end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketPad
