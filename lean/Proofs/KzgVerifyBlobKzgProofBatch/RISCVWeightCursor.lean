import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopPair
import Proofs.KzgVerifyBlobKzgProofBatch.WeightInvariant

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Loops (Guard Back test back)

def loop (p : Bool) : Loop := if p then .products else .powers
def tested (p : Bool) (s : CPU) := Crypto.Poly1305.RISCV64.execute (test (loop p)) s
def guardLog (p : Bool) (s : CPU) : Events := Crypto.Poly1305.RISCV64.observations (test (loop p)) s

open Crypto.AES128CTR.RISCV64 (observations DataGrants runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsXmd.RISCV64 (ins lift)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.KzgVerifyBlobKzgProofBatch.Image (riscvShaCalls)
open Crypto.RISCV64 (Instruction)

def reload := [core (ins (.load .double 17 2 40) 2)]

theorem linked {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p 672 reload = true := by
  have all : riscvShaCalls.all (fun q => Placed.checkFragment q 672 reload) = true := by decide +kernel
  exact List.all_eq_true.mp all p profile

structure Reload (ctx : Context) (s : CPU) : Prop where
  profile : ctx.profile ∈ riscvShaCalls
  pc : s.pc = ctx.base + 672#64
  code : Placed.Installed ctx.profile ctx.base s
  entry : CodeGrants (Calls.bytes ctx.profile) ctx.base s
  grants : DataGrants reload s

theorem Reload.run {ctx : Context} {s : CPU} (h : Reload ctx s) :
    PointArgs.Path ctx.profile ctx.base s (observations reload s) (runDecoded reload s) :=
  Placed.fragment_replay (linked h.profile) h.pc h.code h.entry h.grants

def resume (p : Bool) (s : CPU) := if p then s else runDecoded reload s
def loadLog (p : Bool) (s : CPU) : Events := if p then [] else observations reload s

def next (p : Bool) (s : CPU) := Crypto.Poly1305.RISCV64.execute (back (loop p)) (resume p s)
def jumpLog (p : Bool) (s : CPU) : Events :=
  loadLog p s ++ Crypto.Poly1305.RISCV64.observations (back (loop p)) (resume p s)

structure Exit (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : CPU) : Prop where
  reload : p = false → Reload ctx s
  jump : Back (loop p) ctx.profile ctx.base i n (resume p s)
  valid : (⟨(resume p s).reg 2 + 40,8⟩ : Region).Valid
  free : (⟨(resume p s).reg 2 + 40,8⟩ : Region).Disjoint r

variable {ctx : Context} {s t : CPU} {p : Bool} {n i : Nat} {r : Region}

theorem resume_state (p : Bool) (s : CPU) :
    (resume p s).reg 2 = s.reg 2 ∧ (resume p s).mem = s.mem := by
  cases p
  · change (Crypto.Poly1305.RISCV64.execute [ins (.load .double 17 2 40) 2] s).reg 2 = s.reg 2 ∧ _
    refine ⟨?_,rfl⟩
    simp (config := {decide := true}) [Crypto.Poly1305.RISCV64.execute,ins,lift,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg]
  · exact ⟨rfl,rfl⟩

theorem Exit.state (h : Exit ctx r n i p s) (lt : i < n) :
    (next p s).reg 2 = s.reg 2 ∧
    ∀ q, r.Contains q → (next p s).mem.cells q = s.mem.cells q := by
  refine ⟨(h.jump.state lt).2.1.trans (resume_state p s).1,?_⟩
  have kept := (h.jump.frame r h.valid h.free).2
  rw [(resume_state p s).2] at kept
  exact kept

theorem guard_same (h : Guard (loop p) ctx.profile ctx.base i n s)
    (k : Guard (loop p) ctx.profile ctx.base i n t) (stack : s.reg 2 = t.reg 2) :
    guardLog p s = guardLog p t :=
  (Loops.same_trace (loop p) s t (h.pc.trans k.pc.symm) stack).1

theorem Exit.trace (h : Exit ctx r n i p s) (k : Exit ctx r n i p t)
    (stack : s.reg 2 = t.reg 2) : jumpLog p s = jumpLog p t := by
  have sp := (resume_state p s).1.trans (stack.trans (resume_state p t).1.symm)
  have same := (Loops.same_trace (loop p) (resume p s) (resume p t)
    (h.jump.pc.trans k.jump.pc.symm) sp).2
  unfold jumpLog
  rw [same]
  cases p
  · have pc := (h.reload rfl).pc.trans (k.reload rfl).pc.symm
    let ops := [ins (.load .double 17 2 40) 2]
    suffices Crypto.Poly1305.RISCV64.observations ops s =
        Crypto.Poly1305.RISCV64.observations ops t from congrArg (· ++ _) this
    simp (config := {decide := true}) [Crypto.Poly1305.RISCV64.observations,ops,ins,lift,
      Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses,pc]
    exact stack
  · rfl

#print axioms linked
#print axioms Reload.run
#print axioms resume_state
#print axioms Exit.state
#print axioms guard_same
#print axioms Exit.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
