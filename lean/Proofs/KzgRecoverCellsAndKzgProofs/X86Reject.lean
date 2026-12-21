import Proofs.KzgRecoverCellsAndKzgProofs.X86Gate
import Proofs.KzgBatchImages.X86Return

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Gate
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.KzgRecoverCellsAndKzgProofs.Image (x86Instructions x86ADXInstructions)
open Crypto.Kzg.BatchImages.X86_64 (leave leave_effect locals decodeChunk)
open Crypto.Kzg.BatchImages.X86_64.Lengths (report effect)
open Range (low high)

def errorOps : Route → List Instr
  | .mismatch => [report]
  | .few => [Range.status true]
  | .many => [Range.status false,⟨.jmp (.rel (-82#64)),2⟩]
  | .proceed => []

def leaveAt : Route → BitVec 64
  | .mismatch => 1379
  | .few => 1399
  | .many => 1339
  | .proceed => 0

def Bound (code : List (Array UInt8)) : Prop :=
  let decode := fun (i n : Nat) => ((code.drop i).take n).mapM decodeChunk
  byteLength (code.take 277) = 1339 ∧
  decode 277 8 = some (leave .recover) ∧
  decode 294 9 = some (errorOps .mismatch ++ leave .recover) ∧
  decode 303 9 = some (errorOps .few ++ leave .recover) ∧
  decode 312 2 = some (errorOps .many)

theorem image : Bound x86Instructions ∧ Bound x86ADXInstructions := by
  unfold Bound
  decide +kernel

private theorem preserved (s : Cpu) (live : s.ms = none) (base : Val)
    (start : s.rip = base + 82#64)
    (below : canonical (base + 1394#64) = true) (above : canonical (base + 1414#64) = true) :
    (Range.run s).regs = s.regs ∧ (Range.run s).flags.df = s.flags.df := by
  have lo : (execute low s).regs = s.regs ∧ (execute low s).flags.df = s.flags.df := by
    simp only [low,execute,List.foldl_cons,List.foldl_nil]
    rw [step_cmp_reg_imm _ _ _ live,step_jcc _ _ (by exact live)
      (fun _ => by simp only [start,BitVec.add_assoc]; exact below)]
    exact ⟨rfl,rfl⟩
  dsimp only [Range.run]
  split
  · rename_i pc
    have ok := (Range.low_effect s live (by rw [start,BitVec.add_assoc]; exact below)).2.2.2
    simp only [high,execute,List.foldl_cons,List.foldl_nil] at *
    rw [step_cmp_reg_imm _ _ _ ok,step_jcc _ _ (by exact ok)
      (fun _ => by simp only [pc,start,BitVec.add_assoc]; exact above)]
    exact lo
  exact lo

theorem stack {v base ptr s} (h : Entry v base ptr s) :
    (runChecks s).regs = s.regs ∧ (runChecks s).flags.df = s.flags.df := by
  have eq : (first s).regs = s.regs ∧ (first s).flags.df = s.flags.df := by
    rw [first,effect _ _ h.live (by rw [h.start,BitVec.add_assoc]; exact h.dest)]
    exact ⟨rfl,rfl⟩
  unfold runChecks
  split
  · rename_i pc
    rw [h.start,BitVec.add_assoc] at pc
    obtain ⟨regs,df⟩ := preserved _ (first_effect h).2.2.2 base pc h.below h.above
    exact ⟨regs.trans eq.1,df.trans eq.2⟩
  exact eq

private theorem info (s : Cpu) (base : Val) (r : Route) (bad : r ≠ .proceed)
    (start : s.rip = base + offset r) (live : s.ms = none)
    (target : canonical (base + 1339#64) = true) :
    let t := execute (errorOps r) s
    t.rip = base + leaveAt r ∧ t.regs.get .rax = r.code ∧ t.regs.get .rsp = s.regs.get .rsp ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.flags.df = s.flags.df := by
  cases r
  case proceed => exact (bad rfl).elim
  all_goals
    simp only [execute,errorOps,report,Range.status,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_imm .d .rax _ (show Live s from live)]
  case many =>
    rw [step_jmp_rel _ (by exact live) (by simp only [start,BitVec.add_assoc]; exact target)]
    exact ⟨by simp only [start,BitVec.add_assoc]; rfl,rfl,rfl,rfl,live,rfl⟩
  all_goals exact ⟨by simp only [start,BitVec.add_assoc]; rfl,rfl,rfl,rfl,live,rfl⟩

theorem returned {v base ptr s} (h : Entry v base ptr s)
    (space : BatchResult.required 0 ≤ v.capacity) (bad : route v ≠ .proceed)
    (target : canonical (base + 1339#64) = true)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp + locals .recover + 48#64)) = true) :
    let u := execute (errorOps (route v)) (runChecks s)
    let t := execute (leave .recover) u
    u.rip = base + leaveAt (route v) ∧ reference v = (t.regs.get .rax,none) ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.regs.get .rsp = s.regs.get .rsp + locals .recover + 56#64 ∧
    t.rip = s.mem.readSize .q (s.regs.get .rsp + locals .recover + 48#64) ∧ t.mem = s.mem ∧
    ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) =
      s.mem.readSize .q (s.regs.get .rsp + locals .recover + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  let u := execute (errorOps (route v)) (runChecks s)
  obtain ⟨pc,mem,ok⟩ := result h
  obtain ⟨pos,rc,sp,memory,live,df⟩ := info _ _ _ bad pc ok target
  have same : u.mem = s.mem := memory.trans mem
  have stackEq : u.regs.get .rsp = s.regs.get .rsp := sp.trans (congrArg (·.get .rsp) (stack h).1)
  have dir : u.flags.df = s.flags.df := df.trans (stack h).2
  obtain ⟨val,health,direction,stk,back,out,regs⟩ :=
    leave_effect .recover u live (by rwa [same,stackEq])
  dsimp only
  rw [val,rc,rejection space bad,direction,dir,stk,back,out,stackEq,same]
  rw [same,stackEq] at regs
  exact ⟨pos,rfl,health,rfl,rfl,rfl,rfl,regs⟩

#print axioms image
#print axioms returned
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Gate
