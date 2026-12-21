import Proofs.KzgVerifyCellKzgProofBatch.X86SearchTransfer

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
open Blocks (Context)
open X86
open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Search (Defined Permitted rights_of_permissions)

def TestAllowed (c : Context) (k : Stack) (r : Rows) :=
  Permitted c.auth (record (c.base + BitVec.ofNat 64 (site r).start) (test r)
    [[rd (k.body+104)],[rd (k.body+112)],[]])

def BackAllowed (c : Context) (k : Stack) (r : Rows) :=
  Permitted c.auth (record (c.base + BitVec.ofNat 64 (site r).increment) (back r)
    [[rd (k.body+104),⟨true,k.body+104,8⟩],[]])

variable {c : Context} {k : Stack} {r : Rows} {s : Cpu}

theorem TestAllowed.grants (h : TestAllowed c k r)
    (pc : s.rip = c.base + BitVec.ofNat 64 (site r).start)
    (sp : s.regs.get .rsp = k.body) (live : s.ms = none)
    (dest : canonical (c.base + BitVec.ofNat 64 (site r).stop) = true) :
    Grants c r .test s := by
  have defined : Defined (test r) := by
    cases r <;> simp only [Defined,test,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq] <;> repeat' first | apply And.intro | intro s | rfl
  have target : canonical (s.rip + (site r).exitDelta) = true := by
    rw [pc,(site r).exit]
    exact dest
  apply rights_of_permissions defined
  · rw [branch r s live target]
    exact live
  · have eq : Native.eventsFor (test r) s = rangeEvents (test r) s := by cases r <;> rfl
    rw [eq,(events r s live).1,pc,addr,sp]
    exact h

theorem BackAllowed.grants (h : BackAllowed c k r)
    (pc : s.rip = c.base + BitVec.ofNat 64 (site r).increment)
    (sp : s.regs.get .rsp = k.body) (live : s.ms = none)
    (dest : canonical (c.base + BitVec.ofNat 64 (site r).start) = true) :
    Native.Rights c.auth s (back r) := by
  have defined : Defined (back r) := by
    cases r <;> simp only [Defined,back,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq] <;> repeat' first | apply And.intro | intro s | rfl
  have target : canonical (s.rip + (site r).backDelta) = true := by
    rw [pc,(site r).back]
    exact dest
  apply rights_of_permissions defined
  · rw [advance r s live target,increased s live]
    exact live
  · have eq : Native.eventsFor (back r) s = rangeEvents (back r) s := by cases r <;> rfl
    rw [eq,(events r s live).2,pc,addr,sp]
    exact h

#print axioms TestAllowed.grants
#print axioms BackAllowed.grants
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
