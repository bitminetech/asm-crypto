import Proofs.BlsCoreVerifyPoint.RISCVAmbient
import Proofs.BlsCoreVerifyPoint.RISCVSerial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage linked_stable)

variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

open Crypto.BlsHashToG2Point (Input savedAt)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Grants CofactorSpace)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsG2Uncompress.RISCV64 (scope)
open Crypto.BlsG2InSubgroup.RISCV64 (scopeAt)
open Crypto.Keccak256 (byteLength)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {c : Context} {g : Grant l.hash c top} {x : Log}

structure Images (l : Layout) (msg : Input l.hash l.msg) (base top : Addr) (sc : BorrowScope) where
  parse : ∀ {k : Stack} {s}, top = savedAt k.child 112 → Landing l msg k base .parse s →
    Included (scope (parserBase base) s) sc
  group : ∀ {k : Stack} {s}, top = savedAt k.child 112 → Landing l msg k base .group s →
    Included (scopeAt s) sc
  pair : ∀ s : CPU, s.pc = base + BitVec.ofInt 64 CallSite.pair.delta →
    BlsPairingCheck.RISCV64.Placement s sc

structure AccessReady (base : Addr) (sc : BorrowScope) (s : CPU) : Prop where
  grants : Crypto.BlsHashToG2Point.RISCV64.Stages.Grants sc (hashBase base) s
  exec : s.mem.canExec base (byteLength riscvInstructions + 2) = true

theorem AccessReady.keep (p : AccessReady base sc s) (h : t.mem.perm = s.mem.perm) : AccessReady base sc t := by
  refine ⟨p.grants.keep h,?_⟩
  rw [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (congrFun h)]
  exact p.exec

theorem Journey.realize (path : Journey base sc g msg dst s x t)
    (inc : Included c.sc sc) (sites : Images l msg base top sc)
    (space : CofactorSpace l.hash (hashBase base) top sc) (p : AccessReady base sc s) :
    Realized ctx s x t ∧ AccessReady base sc t := by
  induction path with
  | wrapper code run =>
    have walk := wrapper_walk run ⟨code.bytes,p.exec⟩
    exact ⟨.hash (.regular walk p.grants),p.keep walk.stable.permissions⟩
  | parse eq land run =>
    exact ⟨.parse run (sites.parse eq land),p.keep run.stable.permissions⟩
  | group eq land run =>
    obtain ⟨_,_,_,_,_,_,history⟩ := run.run
    exact ⟨.group run (sites.group eq land),p.keep (funext history.path.perm)⟩
  | negate _ _ run =>
    exact ⟨.hash (.regular run.walk p.grants),p.keep run.walk.stable.permissions⟩
  | hash _ run out =>
    exact ⟨.hash (run.realize p.grants inc space),p.keep out.frame.access.perms⟩
  | pairing pc run _ =>
    exact ⟨.pairing run (sites.pair _ pc),p.keep (pair_access run).perms⟩
  | append _ _ ih jh =>
    obtain ⟨first,next⟩ := ih p
    obtain ⟨second,finish⟩ := jh next
    exact ⟨first.append second,finish⟩

#print axioms AccessReady.keep
#print axioms Journey.realize

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
