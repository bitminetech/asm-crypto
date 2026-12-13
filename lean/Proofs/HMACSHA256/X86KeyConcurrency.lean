import Proofs.HMACSHA256.X86KeyResources
import Proofs.HMACSHA256.X86Scheduling
import Proofs.HMACSHA256.X86Platform

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)

def linkedCode (base p : Val) : Prop :=
  (imageRegion (shaAddress base)).Contains p ∨
    ∃ r : Routine, (r = entry ∨ r = key ∨ r = finish) ∧ (⟨routineAddress base r, r.image.size⟩ : Region).Contains p

def keyBorrow (base : Val) (s : Cpu) (extent : Nat) : BorrowScope where
  shared p := ((imageRegion (shaAddress base)).Contains p ∨ (keyImage base).Contains p) ∨
    (keyInput s extent).Contains p ∨ (keyReturn s).Contains p
  exclusive p := (keyWorkspace s).Contains p ∨ (keyOutput s).Contains p

structure KeyCall (base : Val) (s : Cpu) (input : ByteList) (extent : Nat) (authority : Authority) : Prop where
  layout : input.WellFormed
  accessible : input.size ≤ extent
  sizeBound : input.size < 2 ^ 64
  lengthBound : input.bytes.size < 2 ^ 61
  encoded : EncodedByteList (byteView s.mem) (s.regs.get .rdi) input
  resources : KeyResources base s extent authority
  pc : s.rip = routineAddress base key
  live : s.ms = none
  direction : s.flags.df = false
  shaCanonical : canonical (shaAddress base) = true
  shaLoaded : ImageLoaded (shaAddress base) s.mem
  loaded : key.Loaded (routineAddress base key) s.mem.read
  fetchAuthority : KeyFetchAuthority base s authority

theorem key_execution_concurrent {base : Val} {s : Cpu} {input : ByteList} {extent : Nat}
    {authority : Authority} (caller : KeyCall base s input extent authority)
    (rights : ScopedAuthority (keyBorrow base s extent) authority)
    (environment : Environment (keyBorrow base s extent)) :
    ∃ out, LinkedSchedule base authority environment 0 s (keyNativeEvents base s input) out ∧
      out.ms = none ∧ out.regs.get .rax = 0 ∧ out.flags.df = s.flags.df ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      (∀ i : Fin 64, out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = (hmacKey input)[i.val].toBitVec) ∧
      (∀ p, (keyBorrow base s extent).protected p → ¬ (keyWorkspace s).Contains p →
        ¬ (keyOutput s).Contains p → out.mem.read p = s.mem.read p) ∧
      (∀ e ∈ keyNativeEvents base s input, CallAccess (keyBorrow base s extent) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      platformState out = platformState s := by
  let scope := keyBorrow base s extent
  obtain ⟨serial, ⟨result⟩⟩ := key_execution_from_caller base s input extent authority caller.layout caller.accessible
    caller.sizeBound caller.lengthBound caller.encoded caller.resources caller.pc caller.live caller.direction
    caller.shaCanonical caller.shaLoaded caller.loaded
  have executed := result.native caller.fetchAuthority
  have owned := executed.borrowed_accesses rights
  obtain ⟨mem, scheduled, same⟩ := executed.schedule environment owned 0 s.mem (KeepsBorrowed.refl scope _)
  exact ⟨{serial with mem := mem}, scheduled, result.live, result.status, result.direction, result.sp, result.link,
    result.saved,
    fun i => (same _ (.inr (.inr (caller_region_contains_offset (keyOutput s)
      caller.resources.outputValid i.val i.isLt)))).trans (result.bytes i),
    fun p protectedCell offStack offOutput => (same p protectedCell).trans (result.frame p offStack offOutput),
    owned, executed.platform⟩


/-- Caller-owned permissions are independent of the rest of the machine's grants.
The internal proof view intersects those grants with this call's borrow. -/
structure KeyCaller (base : Val) (s : Cpu) (input : ByteList) (extent : Nat) (authority : Authority) : Prop where
  layout : input.WellFormed
  accessible : input.size ≤ extent
  sizeBound : input.size < 2 ^ 64
  lengthBound : input.bytes.size < 2 ^ 61
  encoded : EncodedByteList (byteView s.mem) (s.regs.get .rdi) input
  resources : KeyResources base s extent authority
  pc : s.rip = routineAddress base key
  live : s.ms = none
  direction : s.flags.df = false
  shaLoaded : ImageLoaded (shaAddress base) s.mem
  loaded : key.Loaded (routineAddress base key) s.mem.read
  keyExecutable : ∀ p, (keyImage base).Contains p → authority.executable p
  returnRead : ∀ p, (keyReturn s).Contains p → canonical p = true ∧ authority.readable p

def keyAuthority (base : Val) (s : Cpu) (extent : Nat) (authority : Authority) : Authority where
  readable p := authority.readable p ∧ (keyBorrow base s extent).protected p
  writable p := authority.writable p ∧ (keyBorrow base s extent).exclusive p
  executable p := authority.executable p ∧ (keyBorrow base s extent).protected p

theorem keyAuthority_scoped (base : Val) (s : Cpu) (extent : Nat) (authority : Authority) :
    ScopedAuthority (keyBorrow base s extent) (keyAuthority base s extent authority) :=
  ⟨fun _ p => p.2, fun _ p => p.2, fun _ p => p.2⟩

theorem KeyCaller.restrict {base s input extent authority} (caller : KeyCaller base s input extent authority) :
    KeyCall base s input extent (keyAuthority base s extent authority) := by
  let g := caller.resources
  have shaByte (i : Nat) (h : i < codeEnd) :
      (imageRegion (shaAddress base)).Contains (shaAddress base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ g.imageValid i (by change i < image.size; exact Nat.lt_of_lt_of_le h (by decide +kernel))
  have textByte (i : Nat) (h : i < key.image.size) :
      (keyImage base).Contains (routineAddress base key + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ g.keyImageValid i h
  refine ⟨caller.layout, caller.accessible, caller.sizeBound, caller.lengthBound, caller.encoded, ?_, caller.pc,
    caller.live, caller.direction, ?_, caller.shaLoaded, caller.loaded, ?_⟩
  · exact { g with
      inputRead := fun p h => ⟨g.inputRead p h, .inl (.inr (.inl h))⟩
      outputWrite := fun p h => ⟨g.outputWrite p h, .inr h⟩
      stackRead := fun p h => ⟨g.stackRead p h, .inr (.inl h)⟩
      stackWrite := fun p h => ⟨g.stackWrite p h, .inl h⟩
      codeRead := fun p h => ⟨g.codeRead p h, .inl (.inl (.inl h))⟩
      shaExecutable := fun i h => ⟨g.shaExecutable i h, .inl (.inl (.inl (shaByte i h)))⟩ }
  · simpa using g.codeCanonical _ (shaByte 0 (by decide))
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have p := textByte i hi
      exact ⟨g.helperCanonical _ p, caller.keyExecutable _ p, .inl (.inl (.inr p))⟩
    · intro i hi write
      exact write.2.elim (fun h => g.stackKeyImage _ ⟨h, textByte i hi⟩)
        (fun h => g.outputKeyImage _ ⟨h, textByte i hi⟩)
    · intro i hi
      have p := caller_region_contains_offset _ g.returnValid i hi
      exact ⟨(caller.returnRead _ p).1, (caller.returnRead _ p).2, .inl (.inr (.inr p))⟩

private theorem keyStep_authority {base s e t extent saved authority}
    (run : ProgramStep base (keyAuthority base saved extent authority) s e t) :
    ProgramStep base authority s e t := by
  cases run with
  | localStep body fetched known live direction data rights =>
    refine .localStep body fetched known live direction data ⟨?_, ?_⟩
    · intro p inside
      exact ⟨(rights.1 p inside).1, (rights.1 p inside).2.1⟩
    · intro a occurrence p inside
      have grant := rights.2 a occurrence p inside
      cases w : a.write <;> simp only [w, if_true, if_false, Bool.false_eq_true] at grant ⊢
      all_goals exact ⟨grant.1, grant.2.1⟩

theorem LinkedSchedule.keyAuthority {base saved extent authority scope} {env : Environment scope}
    {tick s events out} (run : LinkedSchedule base (keyAuthority base saved extent authority) env tick s events out) :
    LinkedSchedule base authority env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | localStep step raceFree _ ih => exact .localStep (keyStep_authority step) raceFree ih
  | hash schedule _ ih => exact .hash schedule ih

theorem key_execution_authorized {base : Val} {s : Cpu} {input : ByteList} {extent : Nat}
    {authority : Authority} (caller : KeyCaller base s input extent authority)
    (environment : Environment (keyBorrow base s extent)) :
    ∃ out, LinkedSchedule base authority environment 0 s (keyNativeEvents base s input) out ∧
      out.ms = none ∧ out.regs.get .rax = 0 ∧ out.flags.df = s.flags.df ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      (∀ i : Fin 64, out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = (hmacKey input)[i.val].toBitVec) ∧
      (∀ p, (keyBorrow base s extent).protected p → ¬ (keyWorkspace s).Contains p →
        ¬ (keyOutput s).Contains p → out.mem.read p = s.mem.read p) ∧
      (∀ e ∈ keyNativeEvents base s input, CallAccess (keyBorrow base s extent) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      platformState out = platformState s := by
  obtain ⟨out, schedule, result⟩ := key_execution_concurrent caller.restrict
    (keyAuthority_scoped base s extent authority) environment
  exact ⟨out, schedule.keyAuthority, result⟩

end Crypto.HMACSHA256.X86_64
