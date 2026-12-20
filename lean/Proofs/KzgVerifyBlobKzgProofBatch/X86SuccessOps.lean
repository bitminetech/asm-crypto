import Proofs.KzgVerifyBlobKzgProofBatch.X86Gate

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Success
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)

def status : List Instr := [⟨.mov .d (.reg .rax) (.imm 0),5⟩]
def ops := status ++ leave .blob
def cpu (s : Cpu) := execute ops s
def log (s : Cpu) := observations ops s

def checked (adx : Bool) (p : Placement) := Block.checkSequence (Calls.bytes adx p) 2268 ops

theorem placed (adx : Bool) {p : Placement} (placed : p ∈ Calls.profiles adx) :
    checked adx p = true := by
  have all : (Calls.profiles adx).all (checked adx) = true := by cases adx <;> decide +kernel
  exact List.all_eq_true.mp all p placed

theorem reported (s : Cpu) (live : s.ms = none) :
    let u := execute status s
    u.regs.get .rax = 0 ∧ u.ms = none ∧ u.mem = s.mem ∧ u.regs.get .rsp = s.regs.get .rsp ∧
      u.flags.df = s.flags.df ∧ u.rip = s.rip + 5#64 := by
  simp only [execute,status,List.foldl_cons,List.foldl_nil,step_mov_reg_imm _ _ _ (show Live s from live)]
  exact ⟨rfl,live,trivial,rfl,trivial,trivial⟩

theorem length (s : Cpu) : (log s).length = 9 := rfl

#print axioms placed
#print axioms reported
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Success
