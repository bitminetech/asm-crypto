import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

variable {child : Extension ctx} {body : Events}

open Crypto.BlsClearCofactor.RISCV64 (Included)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_outside)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.KzgValidateG1.RISCV64 (Event scopeAt)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (retained row bytes)
open Crypto.BlsG2Decode.RISCV64 (nested)
open PointArgs (launch)
variable {env : Ambient ctx.parent} {tick : Nat} {m n d : Machine} {x y z : CPU}
    {r : PointRow} {es : List Event}

structure Visit (ctx : Context) (child : Extension ctx) (env : Ambient ctx.parent)
    (tick : Nat) (m : Machine) (s x : CPU) (e : Log) (n : Machine) (t y : CPU) : Prop where
  path : Scheduled ctx child env tick m x e n y
  live : Live ctx.parent n t y
  system : SystemRegistersAgree m n
  access : Allowed ctx.parent e
  rights : Rights ctx t
  fixed : Crypto.BlsXmd.RISCV64.Plain s t

theorem Visit.append (a : Visit ctx child env tick m s x e n t y)
    (b : Visit ctx child env (tick + e.length) n t y f d u z) :
    Visit ctx child env tick m s x (e ++ f) d u z :=
  ⟨.append a.path b.path,b.live,a.system.trans b.system,
    fun op hit => (List.mem_append.mp hit).elim (a.access op) (b.access op),b.rights,a.fixed.trans b.fixed⟩

theorem Flow.visit (h : Flow ctx child s e t) (env : Ambient ctx.parent) (tick : Nat)
    (live : Live ctx.parent m s x) : ∃ n y, Visit ctx child env tick m s x e n t y := by
  obtain ⟨n,y,run,now,sys,access⟩ := h.run env tick live
  exact ⟨n,y,run,now,sys,access,h.next,h.fixed⟩

theorem patched {base : Addr} (site : PointSite base x)
    (inc : Included (scopeAt base x) ctx.parent) (live : Live ctx.parent m s x)
    (run : Crypto.KzgValidateG1.RISCV64.CheckedRun base x
      (nested env inc tick).schedule m es n y) (g : Rights ctx s) :
    Rights ctx (keyAfter (scopeAt base x) s y) := by
  have ret := retained inc live.agree run.run
  refine ⟨g.perm.keep ret.perms,g.placed,g.text.advance ⟨ret.perms,ret.reads,?_⟩⟩
  intro p ro
  apply key_outside
  intro hit
  have own : x.mem.canWrite p 1 = true :=
    Or.elim hit (site.writeStack p) (site.writeOutput p)
  have eq : s.mem.perm p = x.mem.perm p := by
    rw [Arm64.Memory.perm,Arm64.Memory.perm,live.agree.memory p (inc.protectedAt _ (.inr hit))]
  rw [eq] at ro
  simp [Arm64.Memory.canWrite,Arm64.Memory.allPerm,ro] at own

theorem launchMemory (r : PointRow) (p : Placement) (base : Addr) (s : CPU) (mem : Arm64.Memory) :
    launch r.proof p base {s with mem := mem} =
      {(launch r.proof p base s) with mem := mem} := by
  cases r.proof <;> simp (config := {decide := true}) [launch,Calls.entered,PointArgs.ops,
    Crypto.Poly1305.RISCV64.execute,Crypto.BlsXmd.RISCV64.li,Crypto.BlsXmd.RISCV64.ins,
    Crypto.BlsXmd.RISCV64.lift,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.reg,CPU.put]

theorem swapMemory (live : Live ctx.parent m s x) : {s with mem := x.mem} = x := by
  rw [live.agree.pc,live.agree.registers]

#print axioms Visit.append
#print axioms Flow.visit
#print axioms patched
#print axioms launchMemory
#print axioms swapMemory
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
