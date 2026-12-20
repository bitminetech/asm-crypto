import Proofs.KzgVerifyBlobKzgProofBatch.X86TransferBody

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Transport
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Crypto.Kzg.VerifyImpl.X86_64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

def selectOps : Piece → List Instr
  | .generator => [⟨.lea .q .rax {ripRel := true,disp := 0x1e74},7⟩,leaWord .rcx .rax 0 3,
    leaWord .rdx .r14 524784 7]
  | .one => [⟨.lea .q .rcx {ripRel := true,disp := 0x1c0b},7⟩,leaWord .rdx .r14 524880 7]
  | .proofs => [leaWord .rcx .r14 524352 7,leaWord .rdx .r12 8 5]
  | .twist => [⟨.lea .q .rax {ripRel := true,disp := 0x1aea},7⟩,leaWord .rcx .rax 0 3,
    leaWord .rdx .r12 584 8]
  | .real => [⟨.lea .q .rcx {ripRel := true,disp := 0x1898},7⟩,leaWord .rdx .r12 776 8]

def origin (base : BitVec 64) (s : Cpu) : Piece → BitVec 64
  | .generator => base + 8872#64
  | .one => base + 8440#64
  | .proofs => s.regs.get .r14 + 524352#64
  | .twist => base + 8680#64
  | .real => base + 8440#64
def destAddr (s : Cpu) : Piece → BitVec 64
  | .generator => s.regs.get .r14 + 524784#64
  | .one => s.regs.get .r14 + 524880#64
  | .proofs => s.regs.get .r12 + 8#64
  | .twist => s.regs.get .r12 + 584#64
  | .real => s.regs.get .r12 + 776#64

theorem selected_code (c : Piece) (adx : Bool) {p : Placement} (placed : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) (start c) (selectOps c) = true := by
  have all : (Calls.profiles adx).all (fun q => Block.checkSequence (Calls.bytes adx q) (start c) (selectOps c)) = true := by
    cases adx <;> cases c <;> decide +kernel
  exact List.all_eq_true.mp all _ placed

def selected (c : Piece) (s : Cpu) := execute (selectOps c) s

theorem effect (c : Piece) (s : Cpu) (base : BitVec 64)
    (pc : s.rip = base + BitVec.ofNat 64 (start c)) (live : s.ms = none) :
    let t := selected c s
    t.regs.get .rcx = origin base s c ∧ t.regs.get .rdx = destAddr s c ∧
    t.rip = base + BitVec.ofNat 64 (body c) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧ t.ms = none := by
  cases c <;> simp only [selected,execute,selectOps,leaWord,fromReg,List.foldl_cons,List.foldl_nil]
  all_goals simp (disch := first | exact live | rfl) only [step_lea]
  all_goals simp (config := {decide := true}) [Value.writeView_q,Regs.get_set_ne,Regs.get_set_same,
    Ea.offset,pc,live,origin,destAddr,start,body,BitVec.add_assoc]

#print axioms selected_code
#print axioms effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Transport
