import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketPoints

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketCount
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

def ops : List Instr :=
  [leaWord .r12 .r14 524928 7,
    ⟨.mov .q (.mem {base := some .r12}) (.imm 2),8⟩]

def cpu (s : Cpu) := execute ops s
def log (s : Cpu) : Events := eventsFor ops s

theorem linked (adx : Bool) {q : Placement} (profile : q ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx q) 1457 ops = true := by
  have all : (Calls.profiles adx).all (fun k => Block.checkSequence (Calls.bytes adx k) 1457 ops) = true := by
    cases adx <;> decide +kernel
  exact List.all_eq_true.mp all _ profile


theorem effect (s : Cpu) (live : s.ms = none) :
    let t := cpu s
    t.rip = s.rip + 15#64 ∧ PointArgs.sp t = PointArgs.sp s ∧
    t.regs.get .r12 = s.regs.get .r14 + 524928#64 ∧ t.regs.get .r14 = s.regs.get .r14 ∧
    (byteView t.mem) = (byteView s.mem).write64 (s.regs.get .r14 + 524928#64) 2#64 := by
  unfold cpu
  simp only [ops,execute,List.foldl_cons,List.foldl_nil,lea_word_effect _ _ _ _ _ live]
  rw [store_imm_q _ .r12 0 2 8 (by exact live)]
  simp (config := {decide := true}) [PointArgs.sp,Regs.get_set_ne,BitVec.add_assoc,
    Crypto.X86_64.byteView_write64]

#print axioms linked
#print axioms effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketCount
