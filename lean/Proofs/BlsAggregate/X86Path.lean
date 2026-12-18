import Proofs.BlsAggregate.X86ParserPair
import Proofs.BlsAggregate.X86Compress
import Proofs.BlsAggregate.X86Add
import Proofs.BlsG2Add.X86Equal
import Proofs.BlsG2Affine.X86Schedule

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

def Held {I : Type} (scope : BorrowScope) (f : Family I) : Prop :=
  ∀ i, ∀ j < byteLength (f.bytes i), scope.protected (f.address i + BitVec.ofNat 64 j)

structure Images (fast : Bool) (base : Val) (scope : BorrowScope) : Prop where
  parent : Held scope (mainFamily base)
  parse : Held scope (BlsG2Uncompress.X86_64.completedFamily fast (Child.parse.receiver base))
  add : ∀ {start : Cpu} (_pc : start.rip = Child.add.receiver base), @BlsG2Add.X86_64.ImageBorrow ⟨fast⟩ start scope
  compressHead : ∀ (_profile : fast = false), Held scope (BlsG2Compress.X86_64.family (Child.compress.receiver base))
  leaf : ∀ (_profile : fast = false), Held scope (BlsG2Compress.X86_64.leaves (Child.compress.receiver base))
  affine : ∀ (_profile : fast = false) {start : Cpu} (_pc : start.rip = BlsG2Compress.X86_64.Callee.affine.base (Child.compress.receiver base)), @BlsG2Affine.X86_64.ImageBorrow ⟨false⟩ start scope
  compressHeadADX : ∀ (_profile : fast = true), Held scope (BlsG2Compress.X86_64.ADX.family (Child.compress.receiver base))
  leafADX : ∀ (_profile : fast = true), Held scope (BlsG2Compress.X86_64.ADX.leaves (Child.compress.receiver base))
  affineADX : ∀ (_profile : fast = true) {start : Cpu} (_pc : start.rip = BlsG2Compress.X86_64.ADX.Callee.affine.base (Child.compress.receiver base)), @BlsG2Affine.X86_64.ImageBorrow ⟨true⟩ start scope

inductive Path (fast : Bool) (base : Val) (a : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path fast base a s [] s
  | join {s m t : Cpu} {e f : List Event}
      (l : Path fast base a s e m) (r : Path fast base a m f t) :
      Path fast base a s (e ++ f) t
  | parent {s t : Cpu} {e : List Event} (walk : LinkedReplay (mainFamily base) a s e t) :
      Path fast base a s e t
  | parse {s t : Cpu} {e : List Event} (walk : LinkedReplay (BlsG2Uncompress.X86_64.completedFamily fast (Child.parse.receiver base)) a s e t) :
      Path fast base a s e t
  | add {s t : Cpu} {e : List Event} {start : Cpu} (pc : start.rip = Child.add.receiver base)
      (walk : @BlsG2Add.X86_64.Path ⟨fast⟩ start a s e t) :
      Path fast base a s e t
  | compressHead {s t : Cpu} {e : List Event} (profile : fast = false)
      (walk : LinkedReplay (BlsG2Compress.X86_64.family (Child.compress.receiver base)) a s e t) :
      Path fast base a s e t
  | leaf {s t : Cpu} {e : List Event} (profile : fast = false)
      (walk : LinkedReplay (BlsG2Compress.X86_64.leaves (Child.compress.receiver base)) a s e t) :
      Path fast base a s e t
  | affine {s t : Cpu} {e : List Event} (profile : fast = false) {start : Cpu} (pc : start.rip = BlsG2Compress.X86_64.Callee.affine.base (Child.compress.receiver base))
      (walk : @BlsG2Affine.X86_64.Path ⟨false⟩ start a s e t) :
      Path fast base a s e t
  | compressHeadADX {s t : Cpu} {e : List Event} (profile : fast = true)
      (walk : LinkedReplay (BlsG2Compress.X86_64.ADX.family (Child.compress.receiver base)) a s e t) :
      Path fast base a s e t
  | leafADX {s t : Cpu} {e : List Event} (profile : fast = true)
      (walk : LinkedReplay (BlsG2Compress.X86_64.ADX.leaves (Child.compress.receiver base)) a s e t) :
      Path fast base a s e t
  | affineADX {s t : Cpu} {e : List Event} (profile : fast = true) {start : Cpu} (pc : start.rip = BlsG2Compress.X86_64.ADX.Callee.affine.base (Child.compress.receiver base))
      (walk : @BlsG2Affine.X86_64.Path ⟨true⟩ start a s e t) :
      Path fast base a s e t

inductive Scheduled (fast : Bool) (base : Val) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : Scheduled fast base a env tick s [] s
  | join {tick : Nat} {s m t : Cpu} {e f : List Event}
      (l : Scheduled fast base a env tick s e m) (r : Scheduled fast base a env (tick + e.length) m f t) :
      Scheduled fast base a env tick s (e ++ f) t
  | parent {tick : Nat} {s t : Cpu} {e : List Event} (walk : LinkedSchedule (mainFamily base) a env tick s e t) :
      Scheduled fast base a env tick s e t
  | parse {tick : Nat} {s t : Cpu} {e : List Event} (walk : LinkedSchedule (BlsG2Uncompress.X86_64.completedFamily fast (Child.parse.receiver base)) a env tick s e t) :
      Scheduled fast base a env tick s e t
  | add {tick : Nat} {s t : Cpu} {e : List Event} {start : Cpu} (pc : start.rip = Child.add.receiver base)
      (walk : @BlsG2Add.X86_64.ScheduledPath ⟨fast⟩ start a scope env tick s e t) :
      Scheduled fast base a env tick s e t
  | compressHead {tick : Nat} {s t : Cpu} {e : List Event} (profile : fast = false)
      (walk : LinkedSchedule (BlsG2Compress.X86_64.family (Child.compress.receiver base)) a env tick s e t) :
      Scheduled fast base a env tick s e t
  | leaf {tick : Nat} {s t : Cpu} {e : List Event} (profile : fast = false)
      (walk : LinkedSchedule (BlsG2Compress.X86_64.leaves (Child.compress.receiver base)) a env tick s e t) :
      Scheduled fast base a env tick s e t
  | affine {tick : Nat} {s t : Cpu} {e : List Event} (profile : fast = false) {start : Cpu} (pc : start.rip = BlsG2Compress.X86_64.Callee.affine.base (Child.compress.receiver base))
      (walk : @BlsG2Affine.X86_64.ScheduledPath ⟨false⟩ start a scope env tick s e t) :
      Scheduled fast base a env tick s e t
  | compressHeadADX {tick : Nat} {s t : Cpu} {e : List Event} (profile : fast = true)
      (walk : LinkedSchedule (BlsG2Compress.X86_64.ADX.family (Child.compress.receiver base)) a env tick s e t) :
      Scheduled fast base a env tick s e t
  | leafADX {tick : Nat} {s t : Cpu} {e : List Event} (profile : fast = true)
      (walk : LinkedSchedule (BlsG2Compress.X86_64.ADX.leaves (Child.compress.receiver base)) a env tick s e t) :
      Scheduled fast base a env tick s e t
  | affineADX {tick : Nat} {s t : Cpu} {e : List Event} (profile : fast = true) {start : Cpu} (pc : start.rip = BlsG2Compress.X86_64.ADX.Callee.affine.base (Child.compress.receiver base))
      (walk : @BlsG2Affine.X86_64.ScheduledPath ⟨true⟩ start a scope env tick s e t) :
      Scheduled fast base a env tick s e t

variable {fast : Bool} {base : Val} {a : Authority} {s m t : Cpu} {e f : List Event} {scope : BorrowScope}

theorem Path.append (l : Path fast base a s e m) (r : Path fast base a m f t) :
    Path fast base a s (e ++ f) t := .join l r

theorem Path.rights (path : Path fast base a s e t) (rights : ScopedAuthority scope a) :
    ∀ x ∈ e, CallAccess scope (ReportedAccess x.1 x.2.1 x.2.2) := by
  letI : BlsG2Double.X86_64.FeatureProfile := ⟨fast⟩
  induction path with
  | nil => simp
  | join _ _ l r =>
    intro x h
    exact (List.mem_append.mp h).elim (l x) (r x)
  | parent walk => exact walk.borrowed_accesses rights
  | parse walk => exact walk.borrowed_accesses rights
  | add pc walk => exact walk.rights rights
  | compressHead profile walk => exact walk.borrowed_accesses rights
  | leaf profile walk => exact walk.borrowed_accesses rights
  | affine profile pc walk =>
    letI : BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩
    exact walk.rights rights
  | compressHeadADX profile walk => exact walk.borrowed_accesses rights
  | leafADX profile walk => exact walk.borrowed_accesses rights
  | affineADX profile pc walk =>
    letI : BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩
    exact walk.rights rights

theorem Path.platform (path : Path fast base a s e t) : platformState t = platformState s := by
  letI : BlsG2Double.X86_64.FeatureProfile := ⟨fast⟩
  induction path with
  | nil => rfl
  | join _ _ l r => exact r.trans l
  | parent walk => exact walk.keeps_platform
  | parse walk => exact walk.keeps_platform
  | add pc walk => exact walk.platform
  | compressHead profile walk => exact walk.keeps_platform
  | leaf profile walk => exact walk.keeps_platform
  | affine profile pc walk =>
    letI : BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩
    exact walk.platform
  | compressHeadADX profile walk => exact walk.keeps_platform
  | leafADX profile walk => exact walk.keeps_platform
  | affineADX profile pc walk =>
    letI : BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩
    exact walk.platform

theorem Path.scheduled (path : Path fast base a s e t)
    (env : Environment scope) (rights : ScopedAuthority scope a) (held : Images fast base scope)
    (tick : Nat) (mem : Mem) (same : KeepsBorrowed scope s.mem.read mem.read) :
    ∃ out, Scheduled fast base a env tick {s with mem := mem} e {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  letI : BlsG2Double.X86_64.FeatureProfile := ⟨fast⟩
  induction path generalizing tick mem with
  | nil => exact ⟨mem,.nil _ _,same⟩
  | @join u v w first last _ _ l r =>
    obtain ⟨m,p,h⟩ := l tick mem same
    obtain ⟨n,q,k⟩ := r (tick + first.length) m h
    exact ⟨n,.join p q,k⟩
  | parent walk =>
    obtain ⟨m,p,h⟩ := walk.scheduled env rights (held.parent) tick mem same
    exact ⟨m,.parent p,h⟩
  | parse walk =>
    obtain ⟨m,p,h⟩ := walk.scheduled env rights (held.parse) tick mem same
    exact ⟨m,.parse p,h⟩
  | add pc walk =>
    obtain ⟨m,p,h⟩ := walk.scheduled env rights (held.add pc) tick mem same
    exact ⟨m,.add pc p,h⟩
  | compressHead profile walk =>
    obtain ⟨m,p,h⟩ := walk.scheduled env rights (held.compressHead profile) tick mem same
    exact ⟨m,.compressHead profile p,h⟩
  | leaf profile walk =>
    obtain ⟨m,p,h⟩ := walk.scheduled env rights (held.leaf profile) tick mem same
    exact ⟨m,.leaf profile p,h⟩
  | affine profile pc walk =>
    letI : BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩
    obtain ⟨m,p,h⟩ := walk.scheduled env rights (held.affine profile pc) tick mem same
    exact ⟨m,.affine profile pc p,h⟩
  | compressHeadADX profile walk =>
    obtain ⟨m,p,h⟩ := walk.scheduled env rights (held.compressHeadADX profile) tick mem same
    exact ⟨m,.compressHeadADX profile p,h⟩
  | leafADX profile walk =>
    obtain ⟨m,p,h⟩ := walk.scheduled env rights (held.leafADX profile) tick mem same
    exact ⟨m,.leafADX profile p,h⟩
  | affineADX profile pc walk =>
    letI : BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩
    obtain ⟨m,p,h⟩ := walk.scheduled env rights (held.affineADX profile pc) tick mem same
    exact ⟨m,.affineADX profile pc p,h⟩

#print axioms Path.append
#print axioms Path.rights
#print axioms Path.platform
#print axioms Path.scheduled

end Crypto.BlsAggregate.X86_64
