import Proofs.BlsSign.X86Serial
import Proofs.BlsHashToG2.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte platformState Environment byteView ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Included Permits)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨hasADX⟩
variable {base top : Val} {auth : Authority} {l : Layout} {sc : BorrowScope} {c : Context}
  {s t u v a : Cpu} {e f : List Event} {g : Grant l.child c top}
  {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}


open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority)
inductive Scheduled (base : Val) (c : Context) (auth : Authority)
    {sc : BorrowScope} (env : Environment sc) : Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s e t} (run : LinkedSchedule (profileWrapperFamily hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | worker {tick s e t} (run : BlsHashToG2Point.X86_64.Stages.Scheduled (workerBase base)
      c auth env tick s e t) : Scheduled base c auth env tick s e t
  | parser {tick s e t r} (inside : Within r auth)
      (run : LinkedSchedule (parserFamily hasADX base) r env tick s e t) :
      Scheduled base c auth env tick s e t
  | multiply {tick s e t} (d : BlsG2Mul.Standard.X86_64.Resources (mulBase hasADX base))
      (eq : d.authority = auth)
      (run : BlsG2Mul.Standard.X86_64.ScheduledPath d.cpu
        (BlsG2Mul.Standard.X86_64.clip d).authority env tick s e t) :
      Scheduled base c auth env tick s e t
  | regular {tick s e f t u v} (speed : hasADX = false) (d : BlsG2Compress.X86_64.Caller (compressBase hasADX base))
      (eq : d.authority = auth)
      (front : LinkedSchedule (BlsG2Compress.X86_64.family (compressBase hasADX base))
        (BlsG2Compress.X86_64.clip d).authority env tick s (BlsG2Compress.X86_64.affineTrace (compressBase hasADX base) d.cpu) u)
      (middle : letI : BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩
        @BlsG2Affine.X86_64.ScheduledPath ⟨false⟩
        (BlsG2Compress.X86_64.affineCall (BlsG2Compress.X86_64.clip d)).cpu (BlsG2Compress.X86_64.affineCall (BlsG2Compress.X86_64.clip d)).authority
        sc env (tick + (BlsG2Compress.X86_64.affineTrace (compressBase hasADX base) d.cpu).length) u e v)
      (tail : LinkedSchedule (BlsG2Compress.X86_64.leaves (compressBase hasADX base)) (BlsG2Compress.X86_64.clip d).authority
        env (tick + (BlsG2Compress.X86_64.affineTrace (compressBase hasADX base) d.cpu).length + e.length) v f t) :
      Scheduled base c auth env tick s (BlsG2Compress.X86_64.affineTrace (compressBase hasADX base) d.cpu ++ e ++ f) t
  | adx {tick s e f t u v} (speed : hasADX = true) (d : BlsG2Compress.X86_64.ADX.Caller (compressBase hasADX base))
      (eq : d.authority = auth)
      (front : LinkedSchedule (BlsG2Compress.X86_64.ADX.family (compressBase hasADX base))
        (BlsG2Compress.X86_64.ADX.clip d).authority env tick s (BlsG2Compress.X86_64.ADX.affineTrace (compressBase hasADX base) d.cpu) u)
      (middle : letI : BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩
        @BlsG2Affine.X86_64.ScheduledPath ⟨true⟩
        (BlsG2Compress.X86_64.ADX.affineCall (BlsG2Compress.X86_64.ADX.clip d)).cpu (BlsG2Compress.X86_64.ADX.affineCall (BlsG2Compress.X86_64.ADX.clip d)).authority
        sc env (tick + (BlsG2Compress.X86_64.ADX.affineTrace (compressBase hasADX base) d.cpu).length) u e v)
      (tail : LinkedSchedule (BlsG2Compress.X86_64.ADX.leaves (compressBase hasADX base)) (BlsG2Compress.X86_64.ADX.clip d).authority
        env (tick + (BlsG2Compress.X86_64.ADX.affineTrace (compressBase hasADX base) d.cpu).length + e.length) v f t) :
      Scheduled base c auth env tick s (BlsG2Compress.X86_64.ADX.affineTrace (compressBase hasADX base) d.cpu ++ e ++ f) t
  | append {tick s e t f u} (front : Scheduled base c auth env tick s e t)
      (back : Scheduled base c auth env (tick+e.length) t f u) :
      Scheduled base c auth env tick s (e ++ f) u

structure Realized (base : Val) (c : Context) (auth : Authority) (sc : BorrowScope)
    (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  access : Permits sc e
  run : ∀ (env : Environment sc) (tick : Nat) (m : Mem), KeepsBorrowed sc s.mem.read m.read →
    ∃ out, Scheduled base c auth env tick {s with mem := m} e {t with mem := out} ∧
      KeepsBorrowed sc t.mem.read out.read

theorem Realized.append (x : Realized base c auth sc s e t) (y : Realized base c auth sc t f u) :
    Realized base c auth sc s (e ++ f) u := by
  refine ⟨fun r h => (List.mem_append.mp h).elim (x.access r) (y.access r),?_⟩
  intro env tick m same
  obtain ⟨n,p,h⟩ := x.run env tick m same
  obtain ⟨o,q,z⟩ := y.run env (tick+e.length) n h
  exact ⟨o,.append p q,z⟩

theorem Realized.wrapper (p : Entry l msg dst base hasADX auth a) (rights : ScopedAuthority sc auth)
    (run : LinkedReplay (profileWrapperFamily hasADX base) auth s e t) : Realized base c auth sc s e t := by
  refine ⟨run.borrowed_accesses rights,?_⟩
  intro env tick m same
  obtain ⟨out,path,held⟩ := run.scheduled env rights
    (fun _ j hj => rights.exec _ (p.code.code j hj).2) tick m same
  exact ⟨out,.wrapper path,held⟩

theorem Through.realize (h : Through base auth g msg dst t e s)
    (p : Entry l msg dst base hasADX auth a)
    (k : BlsHashToG2Point.X86_64.Stages.Policy l.child (workerBase base) auth sc)
    (inc : Included c.sc sc) (witness : Environment sc) : Realized base c auth sc t e s := by
  cases h with
  | run front point =>
    have child := point.ambient k inc witness
    refine (Realized.wrapper p k.rights front).append ⟨child.access,?_⟩
    intro env tick m same
    obtain ⟨out,r,held⟩ := child.run env tick m same
    exact ⟨out,.worker r,held⟩


theorem Native.realize (h : Native hasADX base auth s e t) (p : Front l msg dst base hasADX auth a)
    (rights : ScopedAuthority sc auth) : Realized base c auth sc s e t := by
  obtain ⟨d,_,fit⟩ := p.installed
  obtain ⟨r,inc,run⟩ := h.linked
  have small : ScopedAuthority sc r := ⟨fun q z => rights.read q (inc.read q z),
    fun q z => rights.write q (inc.write q z),fun q z => rights.exec q (inc.exec q z)⟩
  refine ⟨run.borrowed_accesses small,?_⟩
  intro env tick m same
  obtain ⟨out,path,held⟩ := run.scheduled env small
    (fun _ j hj => rights.exec _ (fit.exec _ (d.code_grants.code j hj).2)) tick m same
  exact ⟨out,.parser inc path,held⟩

theorem Choice.realize (h : Choice base hasADX auth s e t) (p : Front l msg dst base hasADX auth a)
    (rights : ScopedAuthority sc auth) : Realized base c auth sc s e t := by
  cases h with
  | run before branch =>
    cases before with
    | run front parser =>
      exact ((Realized.wrapper p.entry rights front).append (parser.realize p rights)).append
        (Realized.wrapper p.entry rights branch)

theorem MulHop.realize (h : MulHop base auth s e t) (p : Entry l msg dst base hasADX auth a)
    (rights : ScopedAuthority sc auth) : Realized base c auth sc s e t := by
  cases h with
  | run d eq front child =>
    subst auth
    have fit := BlsG2Mul.Standard.X86_64.clip_subset d
    have small : ScopedAuthority sc (BlsG2Mul.Standard.X86_64.clip d).authority :=
      ⟨fun q z => rights.read q (fit.read q z),fun q z => rights.write q (fit.write q z),
        fun q z => rights.exec q (fit.exec q z)⟩
    have code : BlsG2Mul.Standard.X86_64.ImageBorrow d.cpu sc :=
      ⟨fun i j h => rights.exec _ (d.executeCode i j h).2⟩
    refine (Realized.wrapper p rights front).append ⟨child.path.rights small,?_⟩
    intro env tick m same
    obtain ⟨out,path,held⟩ := child.path.scheduled env small code tick m same
    exact ⟨out,.multiply d rfl path,held⟩

#print axioms Realized.append
#print axioms Realized.wrapper
#print axioms Through.realize
#print axioms Native.realize
#print axioms Choice.realize
#print axioms MulHop.realize

end Crypto.BlsSign.X86_64.Stages
