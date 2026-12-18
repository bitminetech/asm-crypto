import Proofs.BlsG2Decode.X86Linked
import Proofs.BlsG2InSubgroup.X86Walk
import Proofs.BlsG2Uncompress.X86Serial

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsG2InSubgroup.X86_64 (Included Permits)
open Crypto.BlsG2Uncompress.X86_64 (completedFamily callerScope linkedCode)
open Crypto.BlsG2Double.X86_64 (weaken_replay weaken_schedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

inductive Serial (adx : Bool) (base : Val) (auth : Authority) : Cpu → List Event → Cpu → Prop where
  | wrapper {s e t} (run : LinkedReplay (wrapperFamily adx base) auth s e t) :
      Serial adx base auth s e t
  | parser {s e t} (run : LinkedReplay (completedFamily adx (parserBase base)) auth s e t) :
      Serial adx base auth s e t
  | subgroup {s e t} (run : @BlsG2InSubgroup.X86_64.Serial ⟨adx⟩ (subgroupBase base) auth s e t) :
      Serial adx base auth s e t
  | append {s e t f u} (head : Serial adx base auth s e t)
      (tail : Serial adx base auth t f u) : Serial adx base auth s (e ++ f) u

inductive Scheduled (adx : Bool) (base : Val) (auth : Authority) {scope : BorrowScope}
    (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s e t} (run : LinkedSchedule (wrapperFamily adx base) auth env tick s e t) :
      Scheduled adx base auth env tick s e t
  | parser {tick s e t} (run : LinkedSchedule (completedFamily adx (parserBase base)) auth env tick s e t) :
      Scheduled adx base auth env tick s e t
  | subgroup {tick s e t}
      (run : @BlsG2InSubgroup.X86_64.Scheduled ⟨adx⟩ (subgroupBase base) auth scope env tick s e t) :
      Scheduled adx base auth env tick s e t
  | append {tick s e t f u} (head : Scheduled adx base auth env tick s e t)
      (tail : Scheduled adx base auth env (tick + e.length) t f u) :
      Scheduled adx base auth env tick s (e ++ f) u

structure Walk (adx : Bool) (base : Val) (auth : Authority) (wide : BorrowScope)
    (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  serial : Serial adx base auth s e t
  platform : platformState t = platformState s
  rights : Permits wide e
  schedule : ∀ (env : Environment wide) (tick : Nat) (m : Mem), KeepsBorrowed wide s.mem.read m.read →
    ∃ out, Scheduled adx base auth env tick {s with mem := m} e {t with mem := out} ∧
      KeepsBorrowed wide t.mem.read out.read

variable {adx : Bool} {base : Val} {a b : Authority} {s t u : Cpu} {e f : List Event} {wide : BorrowScope}

theorem Walk.append (x : Walk adx base a wide s e t) (y : Walk adx base a wide t f u) :
    Walk adx base a wide s (e ++ f) u := by
  refine ⟨.append x.serial y.serial, y.platform.trans x.platform, ?_, ?_⟩
  · intro row hr
    exact (List.mem_append.mp hr).elim (x.rights row) (y.rights row)
  · intro env tick m same
    obtain ⟨n, p, h⟩ := x.schedule env tick m same
    obtain ⟨o, q, z⟩ := y.schedule env (tick + e.length) n h
    exact ⟨o, .append p q, z⟩

theorem Walk.wrapper (sub : Subset b a) (rights : ScopedAuthority wide b)
    (held : ∀ j < byteLength (bytes adx), wide.protected (base + BitVec.ofNat 64 j))
    (run : LinkedReplay (wrapperFamily adx base) b s e t) : Walk adx base a wide s e t := by
  letI : BlsG2Double.X86_64.FeatureProfile := ⟨adx⟩
  refine ⟨.wrapper (weaken_replay sub run), run.keeps_platform, run.borrowed_accesses rights, ?_⟩
  intro env tick m same
  obtain ⟨n, p, h⟩ := run.scheduled env rights (by rintro ⟨⟩ j h; exact held j h) tick m same
  exact ⟨n, .wrapper (weaken_schedule sub p), h⟩

theorem Walk.parser (inc : Included (callerScope adx (parserBase base) s) wide)
    (res : BlsG2Uncompress.X86_64.CallerResources adx (parserBase base) a s)
    (path : BlsG2Uncompress.X86_64.Serial adx (parserBase base) a s e t) : Walk adx base a wide s e t := by
  letI : BlsG2Double.X86_64.FeatureProfile := ⟨adx⟩
  have rights := inc.rights (BlsG1Uncompress.X86_64.parser_authority_scoped a _
    (linkedCode adx (parserBase base)) (fun _ p => .inl (.inr (.inr (.inl p)))))
  have sub : Subset (BlsG2Uncompress.X86_64.callerAuthority adx (parserBase base) s a) a :=
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  refine ⟨.parser (weaken_replay sub path.run), path.run.keeps_platform, path.run.borrowed_accesses rights, ?_⟩
  intro env tick m same
  obtain ⟨n, p, h⟩ := path.run.scheduled env rights (fun i j fit =>
    inc.held _ (.inl (.inr (.inr (.inl (.inl ⟨i, caller_region_contains_offset _ (res.codeValid i) j fit⟩))))))
    tick m same
  exact ⟨n, .parser (weaken_schedule sub p), h⟩

theorem Walk.subgroup {child : BorrowScope} (inc : Included child wide)
    (path : @BlsG2InSubgroup.X86_64.Walk ⟨adx⟩ (subgroupBase base) a child s e t) :
    Walk adx base a wide s e t := by
  letI : BlsG2Double.X86_64.FeatureProfile := ⟨adx⟩
  refine ⟨.subgroup path.serial, path.platform, inc.permissions path.rights, ?_⟩
  intro env tick m same
  obtain ⟨n, p, h⟩ := path.liftSchedule inc env tick m same
  exact ⟨n, .subgroup p, h⟩

#print axioms Walk.append
#print axioms Walk.wrapper
#print axioms Walk.parser
#print axioms Walk.subgroup

end Crypto.BlsG2Decode.X86_64
