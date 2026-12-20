import Proofs.BlsCoreVerify.X86KeyNative
import Proofs.BlsFastAggregateVerifyCached.X86Validated
import Proofs.BlsFastAggregateVerifyCached.X86ChildReturn

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.BlsCoreVerify.X86_64.Stages (KeySite KeyRun)
open Crypto.BlsKeyValidatePoint.X86_64 (Result Resources SamePublic callerAuthority fullStack workStack)
open Crypto.BlsG1Uncompress.X86_64 (callerOutput)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)

def validator (fast : Bool) (base : Val) := CallSite.validate.target fast base

variable {u : Cpu} {events : List Event}
  (v : Space l (stack a) msg dst)
  (z : Validating l msg base fast a n i j keys c point s t)

include z in
theorem Validating.out : callerOutput t = temporary (stack a) := by
  rw [callerOutput,z.output]
  rfl

include z in
theorem Validating.area : fullStack t = regionSlice (stack a).full 1264 2512 := by
  rw [fullStack,z.childStack]
  change Region.mk ((a.regs.get .rsp - 376#64 - 8#64) - 2504#64) 2512 =
    Region.mk ((a.regs.get .rsp - 4152#64) + 1264#64) 2512
  congr 1
  bv_omega

include z v in
theorem Validating.resources (site : KeySite fast (validator fast base) auth t) :
    Resources fast (validator fast base) (callerAuthority fast (validator fast base) t auth) t := by
  have valid := Stack.valid v.room
  refine ⟨⟨z.entry.pc,z.entry.live,site.code,site.image,?_,?_,site.read,site.write,site.parserPC,
    site.subgroupPC,site.reject⟩,⟨?_,site.output,?_,site.returnPC⟩,site.parser,site.subgroup,
    site.literals,site.inputReadonly,site.linkReadonly⟩
  · rw [z.childStack]
    exact Nat.le_trans (by change 2504 ≤ 3768;decide) (Stack.available v.room)
  · rw [z.area]
    exact regionSlice_valid _ _ _ valid (by change 1264+2512 ≤ 4152;decide)
  · rw [z.out]
    exact v.temp.1
  · rw [z.area,z.out]
    have apart := regionSlices_disjoint _ 1264 2512 3776 376 valid
      (by decide) (by change 3776 + 376 ≤ 4152;decide)
    have eq : regionSlice (stack a).full 3776 376 = (stack a).localFrame :=
      Stack.slice_local _
    rw [eq] at apart
    exact fun p hit => apart p ⟨hit.1,v.temp.2 p hit.2⟩

include z v in
theorem Validating.after (hi : l.table.reads i)
    (walk : KeyRun fast (validator fast base) auth t events u) (r : Result t u) :
    Validated l msg base a n i j keys c point u := by
  have child : Child (stack a) (memory t) (memory u) := by
    apply Child.of_depth (len := 2504) (by change 2504 ≤ 3768;decide) v.room (byte_retained _ _)
    intro p away outside
    change some (none,u.mem.read p) = some (none,t.mem.read p)
    rw [walk.run.keeps_unwritable p]
    intro w
    rcases w.2 with hit | hit
    · rw [workStack,fullStack,z.childStack] at hit
      exact away hit
    · rw [z.out] at hit
      exact outside hit
  have data := child.preserve v z.data
  have current := z.resident.child v z.entry r.abi walk.platform z.saved child
  refine ⟨r.abi.returnPC.trans (entered_link z.entry),current,(r.abi.saved 5).trans (z.entry.r15.trans z.cache),
    (r.abi.saved 4).trans (z.entry.r14.trans z.key),?_,data,?_⟩
  · rw [r.status,z.bytes]
  · intro p hp
    have found := r.success p (by rw [z.bytes,← data.table.key i hi];exact hp)
    change BlsG1Double.readPoint (memory u) (t.regs.get .rsi) = p at found
    rw [z.output] at found
    exact found

include z v in
theorem Validating.pair {x y : Cpu} (w : Space l (stack b) msg dst)
    (other : Validating l msg base fast b n i j keys d point x y)
    (hi : l.table.reads i) (same : a.regs.get .rsp = b.regs.get .rsp)
    (left : KeySite fast (validator fast base) auth t)
    (rightSite : KeySite fast (validator fast base) right y) :
    ∃ e u f, List.length e ≤ BlsKeyValidatePoint.X86_64.instructionBound fast ∧
      KeyRun fast (validator fast base) auth t e u ∧ KeyRun fast (validator fast base) right y e f ∧
      Validated l msg base a n i j keys c point u ∧
      Validated l msg base b n i j keys d point f := by
  have eq : stack a = stack b := by simp only [stack,same]
  have publicArgs : SamePublic t y := by
    refine ⟨?_,z.input.trans other.input.symm,?_,(entered_link z.entry).trans (entered_link other.entry).symm,
      z.bytes.trans other.bytes.symm⟩
    · rw [z.childStack,other.childStack,eq]
    · rw [z.output,other.output,eq]
  obtain ⟨e,u,f,p,q,bound,m,r⟩ := BlsKeyValidatePoint.X86_64.paired_serial
    (z.resources v left) (other.resources w rightSite) publicArgs
  have lr : KeyRun fast (validator fast base) auth t e u := ⟨p,m.preservedPlatform⟩
  have rr : KeyRun fast (validator fast base) right y e f := ⟨q,r.preservedPlatform⟩
  exact ⟨e,u,f,bound,lr,rr,z.after v hi lr m,other.after w hi rr r⟩

#print axioms Validating.out
#print axioms Validating.area
#print axioms Validating.resources
#print axioms Validating.after
#print axioms Validating.pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
