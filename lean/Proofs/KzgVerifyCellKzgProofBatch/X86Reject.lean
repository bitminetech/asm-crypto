import Proofs.KzgVerifyCellKzgProofBatch.X86Counts
import Proofs.KzgBatchImages.X86Return

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.CountChecks
open Counts
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (leave locals leave_effect decodeChunk)
open Crypto.Kzg.BatchImages.X86_64.Lengths (report matchesImage linked)
open Crypto.Keccak256 (byteLength)
open Crypto.KzgVerifyCellKzgProofBatch.Image (x86Instructions x86ADXInstructions)

def errorOps : List Instr := [report,⟨.jmp (.rel (-32#64)),2⟩]

def Bound (code : List (Array UInt8)) : Prop :=
  byteLength (code.take 27) = checks.accept.toNat ∧
  byteLength (code.take 460) = 2327 ∧
  ((code.drop 460).take 8).mapM decodeChunk = some (leave .cell) ∧
  ((code.drop 470).take 2).mapM decodeChunk = some errorOps

theorem image : (∀ k : Field, matchesImage x86Instructions k.key ∧
    matchesImage x86ADXInstructions k.key) ∧ Bound x86Instructions ∧ Bound x86ADXInstructions := by
  refine ⟨fun k => by cases k <;> exact linked _,?_⟩
  unfold Bound
  decide +kernel

def restore (s : Cpu) := execute errorOps s

private theorem restore_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 25#64) = true) :
    (restore s).regs.get .rax = 15 ∧ (restore s).rip = s.rip - 25#64 ∧
    (restore s).regs.get .rsp = s.regs.get .rsp ∧ (restore s).mem = s.mem ∧
    (restore s).ms = none ∧ (restore s).flags.df = s.flags.df := by
  have pos : s.rip + 5#64 + 2#64 + (-32#64) = s.rip - 25#64 := by bv_omega
  simp only [restore,execute,errorOps,List.foldl_cons,List.foldl_nil,report]
  rw [step_mov_reg_imm .d .rax _ (show Live s from live),
    step_jmp_rel _ (by exact live) (by rwa [pos])]
  exact ⟨rfl,pos,rfl,rfl,live,rfl⟩

theorem returned (v : Input) (base stack : Word) (ptr : Field → Word) (s : Cpu)
    (valid : Valid v stack ptr (frame s)) (entry : s.rip = base + 71#64)
    (space : BatchResult.required v.commitments.size ≤ v.capacity) (bad : ¬ Matches v)
    (target : canonical (base + 2352#64) = true) (epilogue : canonical (base + 2327#64) = true)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp + locals .cell + 48#64)) = true) :
    let u := restore (checks.run base s).1
    let t := execute (leave .cell) u
    u.rip = base + 2327#64 ∧ reference v = (t.regs.get .rax,none) ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.regs.get .rsp = s.regs.get .rsp + locals .cell + 56#64 ∧
    t.rip = s.mem.readSize .q (s.regs.get .rsp + locals .cell + 48#64) ∧ t.mem = s.mem ∧
    ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) =
      s.mem.readSize .q (s.regs.get .rsp + locals .cell + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  let r := rule v base stack ptr target
  obtain ⟨pc,fr,_⟩ := r.paired (s := s) (t := s) valid valid entry entry
  rw [if_neg bad] at pc
  have result := r.rejected valid entry space pc
  let a := (checks.run base s).1
  change a.rip = base + 2352#64 at pc
  have dst : a.rip - 25#64 = base + 2327#64 := by rw [pc]; bv_omega
  have live : a.ms = none := (congrArg Frame.live fr).trans valid.live
  obtain ⟨rc,pos,sp,mem,ok,df⟩ := restore_effect a live (by rwa [dst])
  have memory := mem.trans (show a.mem = s.mem from congrArg Frame.mem fr)
  have stackEq := sp.trans (show a.regs.get .rsp = s.regs.get .rsp from congrArg Frame.stack fr)
  have dir := df.trans (show a.flags.df = s.flags.df from congrArg Frame.direction fr)
  obtain ⟨val,health,direction,stk,back,out,regs⟩ :=
    leave_effect .cell (restore a) ok (by rwa [memory,stackEq])
  dsimp only
  rw [pos,dst,val,rc,result,direction,dir,stk,back,out,stackEq,memory]
  rw [memory,stackEq] at regs
  exact ⟨rfl,rfl,health,rfl,rfl,rfl,rfl,regs⟩

#print axioms image
#print axioms returned
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.CountChecks
