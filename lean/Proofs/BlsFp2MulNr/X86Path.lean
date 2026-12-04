import Proofs.BlsFp2MulNr.X86Grants

namespace Crypto.BlsFp2MulNr.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (Replay fragment_replay checkFragment DataGrants)
open Crypto.HMACSHA256.X86_64 (returnCode)

def wrapperShape (i : Instr) : Bool :=
  match i.op with
  | .bin .. | .lea .. | .mov .. | .push .. | .pop .. | .ret => true
  | _ => false

private theorem wrapper_replay {s t : Cpu} {ops : List Instr} {events : List Event}
    {base : Val} {a : Authority} (h : Replay x86Instructions base a s ops events t)
    (checked : ops.all wrapperShape = true) :
    Crypto.X86_64.FieldReplay.Replay Image.wrapper.decoder x86Instructions base a s ops events t := by
  induction h with
  | nil => exact .nil _
  | @step s t i tail events data live fetch form observe grants _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have access : Crypto.BlsFpNeg.X86_64.localAccesses s i =
        Crypto.P256.ModAdd.X86_64.dataAccesses s i := by
      rcases i with ⟨op, len⟩
      cases op <;> simp [wrapperShape] at checked
      all_goals rfl
    have localForm : Crypto.BlsFpNeg.X86_64.LocalForm i := by
      cases form with
      | scalar scalar => exact .scalar scalar
      | select _ _ _ _ _ same => simp [same, wrapperShape] at checked
      | selectRegister _ _ _ _ same => simp [same, wrapperShape] at checked
    exact .step live fetch localForm (access.trans observe) grants (ih checked.2)

theorem wrapper_fragment {start curr next : Cpu} {a : Authority} {off : Nat} {ops : List Instr}
    (mapped : Placed start curr a) (checked : checkFragment x86Instructions off ops = true)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 off) (allowed : DataGrants a ops curr)
    (scalar : ops.all wrapperShape = true) (value : execute ops curr = next) (live : next.ms = none) :
    ∃ events, Replay x86Instructions start.rip a curr ops events next ∧ Path start a curr events next := by
  obtain ⟨events, segment⟩ := fragment_replay (s := curr) checked pc (mapped.image .wrapper)
    (mapped.code .wrapper) allowed (value.symm ▸ live)
  rw [value] at segment
  refine ⟨events, segment, ?_⟩
  rw [← List.append_nil events]
  exact .segment .wrapper (wrapper_replay segment scalar) (.nil _)

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice_valid)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem fragments :
    (checkFragment x86Instructions 0 beforeSub = true ∧ beforeSub.all wrapperShape = true) ∧
    (checkFragment x86Instructions 37 beforeAdd = true ∧ beforeAdd.all wrapperShape = true) ∧
    (checkFragment x86Instructions 54 copyStart = true ∧ copyStart.all wrapperShape = true) ∧
    (checkFragment x86Instructions 61 copy = true ∧ copy.all wrapperShape = true) ∧
    (checkFragment x86Instructions 145 (returnCode 56#64 4) = true ∧
      (returnCode 56#64 4).all wrapperShape = true) := by decide +kernel

private theorem call_grants {s u : Cpu} {a : Authority} (site : CallSite) (b : Boundary s) (allowed : Grants s a)
    (mapped : Placed s u a) (pc : u.rip = s.rip + BitVec.ofNat 64 site.offset)
    (sp : u.regs.get .rsp = temporary s) :
    PermittedAccesses a u site.op (callEvent site u).2.2 := by
  constructor
  · rintro p ⟨i, fit, rfl⟩
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply (mapped.code .wrapper).code
    rw [show byteLength Image.wrapper.bytes = 160 by decide +kernel]
    have short : i < 5 := by cases site <;> exact fit
    cases site
    · change 32 + i < 160; omega
    · change 49 + i < 160; omega
  · intro access listed p inside
    change access ∈ [⟨true, u.regs.get .rsp - 8#64, 8⟩] at listed
    obtain rfl := List.mem_singleton.mp listed
    obtain ⟨i, fit, rfl⟩ := inside
    rw [sp, ← nested_addr]
    exact allowed.stackWrite _ (nested_inside s b _ (caller_region_contains_offset _ (nested_valid s b) _ fit))

private theorem jump {s u : Cpu} {a : Authority} (site : CallSite) (b : Boundary s) (allowed : Grants s a)
    (mapped : Placed s u a) (pc : u.rip = s.rip + BitVec.ofNat 64 site.offset)
    (sp : u.regs.get .rsp = temporary s) (live : u.ms = none) :
    Path s a u [callEvent site u] (site.entered s.rip u) :=
  .call site live (fetch_loaded (mapped.image .wrapper) pc (call_cert site).2 (call_cert site).1)
    pc (b.targets site) (call_grants site b allowed mapped pc sp) (.nil _)

private theorem low_read {s : Cpu} {a : Authority} (b : Boundary s) (allowed : Grants s a) (j : Nat) (fit : j < 48) :
    canonical (input s + BitVec.ofNat 64 j) = true ∧ a.readable (input s + BitVec.ofNat 64 j) :=
  allowed.source _ (caller_region_contains_offset _ b.sourceValid _ (by change j < 96; omega))

private theorem high_read {s : Cpu} {a : Authority} (b : Boundary s) (allowed : Grants s a) (j : Nat) (fit : j < 48) :
    canonical (input s + 48#64 + BitVec.ofNat 64 j) = true ∧ a.readable (input s + 48#64 + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
  exact allowed.source _ (caller_region_contains_offset _ b.sourceValid _ (by change 48+j < 96; omega))

private theorem sub_grants (s : Cpu) (b : Boundary s) {a : Authority} (allowed : Grants s a)
    (mapped : Placed s (subEntry s) a) (p : Prepared s (subArgs s)) :
    Crypto.BlsFpSub.X86_64.Grants (Image.subtract.address s) a 0 (subEntry s) := by
  have left : (subEntry s).regs.get .rsi = input s := (called_register .difference s.rip _ _ (by decide)).trans p.left
  have right : (subEntry s).regs.get .rdx = input s + 48#64 := (called_register .difference s.rip _ _ (by decide)).trans p.right
  have dst : (subEntry s).regs.get .rdi = temporary s := (called_register .difference s.rip _ _ (by decide)).trans p.target
  have sp : (subEntry s).regs.get .rsp = (nestedLink s).base := by
    change (CallSite.difference.entered s.rip (subArgs s)).regs.get .rsp = _
    rw [CallSite.entered, Regs.get_set_same, p.rsp, nested_addr]
  refine ⟨(mapped.code .subtract).code, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ j fit
    change canonical ((subEntry s).regs.get .rsi + BitVec.ofNat 64 j) = true ∧ a.readable ((subEntry s).regs.get .rsi + BitVec.ofNat 64 j)
    rw [left]; exact low_read b allowed j fit
  · intro _ j fit
    change canonical ((subEntry s).regs.get .rdx + BitVec.ofNat 64 j) = true ∧ a.readable ((subEntry s).regs.get .rdx + BitVec.ofNat 64 j)
    rw [right]; exact high_read b allowed j fit
  · intro j fit
    exact allowed.constants _ (caller_region_contains_offset _ b.poolValid _ fit)
  · intro j fit
    change canonical ((subEntry s).regs.get .rdi + BitVec.ofNat 64 j) = true ∧ a.writable ((subEntry s).regs.get .rdi + BitVec.ofNat 64 j)
    rw [dst]
    exact allowed.stackWrite _ (scratch_inside s b _ (caller_region_contains_offset _ (scratch_valid s b) _ fit))
  · intro j fit
    change canonical ((subEntry s).regs.get .rsp + BitVec.ofNat 64 j) = true ∧ a.readable ((subEntry s).regs.get .rsp + BitVec.ofNat 64 j)
    rw [sp]
    exact allowed.stackRead _ (nested_inside s b _ (caller_region_contains_offset _ (nested_valid s b) _ fit))

private theorem add_grants (s : Cpu) (b : Boundary s) {a : Authority} (allowed : Grants s a)
    (mapped : Placed s (addEntry s) a) (p : Subtracted s) :
    Crypto.BlsFpAdd.X86_64.Grants (Image.addition.address s) a 0 (addEntry s) := by
  have args : SumArgs (afterSub s) (addArgs s) := sum_args _ p.live
  have left : (addEntry s).regs.get .rsi = input s :=
    (called_register .sum s.rip _ _ (by decide)).trans (args.left.trans p.savedSrc)
  have right : (addEntry s).regs.get .rdx = input s + 48#64 :=
    (called_register .sum s.rip _ _ (by decide)).trans (args.right.trans (congrArg (· + 48#64) p.savedSrc))
  have dst : (addEntry s).regs.get .rdi = output s + 48#64 :=
    (called_register .sum s.rip _ _ (by decide)).trans (args.target.trans (congrArg (· + 48#64) p.savedDst))
  have sp : (addEntry s).regs.get .rsp = (nestedLink s).base := by
    change (CallSite.sum.entered s.rip (addArgs s)).regs.get .rsp = _
    rw [CallSite.entered, Regs.get_set_same, args.rsp, p.rsp, nested_addr]
  have table : (Image.addition.address s) + BitVec.ofNat 64 Crypto.BlsFpAdd.x86ModulusOffset = (pool s).base := by
    change (s.rip + BitVec.ofInt 64 x86AddDelta) + BitVec.ofNat 64 Crypto.BlsFpAdd.x86ModulusOffset =
      (s.rip + BitVec.ofInt 64 x86SubDelta) + BitVec.ofNat 64 Crypto.BlsFpSub.x86ModulusOffset
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  refine ⟨(mapped.code .addition).code, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ j fit
    change canonical ((addEntry s).regs.get .rsi + BitVec.ofNat 64 j) = true ∧ a.readable ((addEntry s).regs.get .rsi + BitVec.ofNat 64 j)
    rw [left]; exact low_read b allowed j fit
  · intro _ j fit
    change canonical ((addEntry s).regs.get .rdx + BitVec.ofNat 64 j) = true ∧ a.readable ((addEntry s).regs.get .rdx + BitVec.ofNat 64 j)
    rw [right]; exact high_read b allowed j fit
  · intro j fit
    rw [table]
    exact allowed.constants _ (caller_region_contains_offset _ b.poolValid _ fit)
  · intro j fit
    change canonical ((addEntry s).regs.get .rdi + BitVec.ofNat 64 j) = true ∧ a.writable ((addEntry s).regs.get .rdi + BitVec.ofNat 64 j)
    rw [dst, BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact allowed.result _ (caller_region_contains_offset _ b.outputValid _ (by change 48+j < 96; omega))
  · intro j fit
    change canonical ((addEntry s).regs.get .rdi + BitVec.ofNat 64 j) = true ∧ a.readable ((addEntry s).regs.get .rdi + BitVec.ofNat 64 j)
    rw [dst]
    exact allowed.readOutput _ (caller_region_contains_offset _ (slice_valid (whole (output s)) 48 48 b.outputValid
      (by change 48+48 ≤ 96; decide) (by decide)) _ fit)
  · intro j fit
    change canonical ((addEntry s).regs.get .rsp + BitVec.ofNat 64 j) = true ∧ a.readable ((addEntry s).regs.get .rsp + BitVec.ofNat 64 j)
    rw [sp]
    exact allowed.stackRead _ (nested_inside s b _ (caller_region_contains_offset _ (nested_valid s b) _ fit))

structure Trace where
  prologue : List Event
  jump₁ : Event
  subtract : List Event
  args : List Event
  jump₂ : Event
  addition : List Event
  setup : List Event
  copied : List Event
  epilogue : List Event

def Trace.events (t : Trace) :=
  t.prologue ++ [t.jump₁] ++ t.subtract ++ t.args ++ [t.jump₂] ++ t.addition ++ t.setup ++ t.copied ++ t.epilogue

structure Route (s : Cpu) (a : Authority) (t : Trace) : Prop where
  prologue : Replay x86Instructions s.rip a s beforeSub t.prologue (subArgs s)
  jump₁ : t.jump₁ = callEvent .difference (subArgs s)
  subtract : Crypto.X86_64.FieldReplay.Replay Image.subtract.decoder Image.subtract.bytes (Image.subtract.address s)
    a (subEntry s) Crypto.BlsFpSub.X86_64.program t.subtract (afterSub s)
  args : Replay x86Instructions s.rip a (afterSub s) beforeAdd t.args (addArgs s)
  jump₂ : t.jump₂ = callEvent .sum (addArgs s)
  addition : Replay Image.addition.bytes (Image.addition.address s)
    a (addEntry s) Crypto.BlsFpAdd.X86_64.program t.addition (afterAdd s)
  setup : Replay x86Instructions s.rip a (afterAdd s) copyStart t.setup (atCopy s)
  copied : Replay x86Instructions s.rip a (atCopy s) copy t.copied (afterCopy s)
  epilogue : Replay x86Instructions s.rip a (afterCopy s) (returnCode 56#64 4) t.epilogue (complete s)

set_option maxHeartbeats 7500000 in
theorem run (s : Cpu) (b : Boundary s) {a : Authority} (allowed : Grants s a) (mapped : Placed s s a) :
    ∃ t, Route s a t ∧ Path s a s t.events (complete s) := by
  have p : Prepared s (subArgs s) := prepared s b.live
  have subtract := subtract_effect s b
  have add := add_effect s b subtract
  have ready := ready_copy s add
  have copied := copy_effect s b ready
  have final := serial_abi s b add copied
  have start : s.rip = s.rip + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  obtain ⟨a0, r0, p0⟩ := wrapper_fragment mapped fragments.1.1 start
    (prepare_grants s b a allowed) fragments.1.2 (rfl : execute beforeSub s = subArgs s) p.live
  have j1 := jump .difference b allowed (p0.keeps_placed mapped) p.pc p.rsp p.live
  have through1 : Path s a s _ (subEntry s) := p0.append j1
  have atSub := through1.keeps_placed mapped
  obtain ⟨a1, r1⟩ := Crypto.BlsFpSub.X86_64.path (s := subEntry s) (rfl : (subEntry s).rip = Image.subtract.address s)
    (atSub.image .subtract) p.live (sub_grants s b allowed atSub p) (atSub.code .subtract).separate
  have p1 : Path s a (subEntry s) a1 (afterSub s) := by
    rw [← List.append_nil a1]
    exact .segment .subtract r1 (.nil _)
  have subDone := through1.append p1
  have args : SumArgs (afterSub s) (addArgs s) := sum_args _ subtract.live
  obtain ⟨a2, r2, p2⟩ := wrapper_fragment (subDone.keeps_placed mapped) fragments.2.1.1 subtract.pc
    (arguments_grants a _) fragments.2.1.2 (rfl : execute beforeAdd (afterSub s) = addArgs s) args.live
  have atArgs := subDone.append p2
  have pc : (addArgs s).rip = s.rip + 49#64 := by rw [args.pc, subtract.pc, BitVec.add_assoc]; rfl
  have j2 := jump .sum b allowed (atArgs.keeps_placed mapped) pc (args.rsp.trans subtract.rsp) args.live
  have through2 : Path s a s _ (addEntry s) := atArgs.append j2
  have atAdd := through2.keeps_placed mapped
  obtain ⟨a3, r3⟩ := Crypto.BlsFpAdd.X86_64.path (s := addEntry s) (rfl : (addEntry s).rip = Image.addition.address s)
    (atAdd.image .addition) args.live (add_grants s b allowed atAdd subtract) (atAdd.code .addition).separate
  have p3 : Path s a (addEntry s) a3 (afterAdd s) := by
    rw [← List.append_nil a3]
    exact .modular r3 (.nil _)
  have addDone := through2.append p3
  obtain ⟨a4, r4, p4⟩ := wrapper_fragment (addDone.keeps_placed mapped) fragments.2.2.1.1 add.pc
    (start_copy_grants a _) fragments.2.2.1.2 (rfl : execute copyStart (afterAdd s) = atCopy s) ready.live
  have setupDone := addDone.append p4
  obtain ⟨a5, r5, p5⟩ := wrapper_fragment (setupDone.keeps_placed mapped) fragments.2.2.2.1.1 ready.cursor
    (copying_grants s b a allowed ready 6 (by decide)) fragments.2.2.2.1.2
    (rfl : execute copy (atCopy s) = afterCopy s) copied.live
  have copyDone := setupDone.append p5
  obtain ⟨a6, r6, p6⟩ := wrapper_fragment (copyDone.keeps_placed mapped) fragments.2.2.2.2.1 copied.cursor
    (leave_grants s b a allowed copied) fragments.2.2.2.2.2
    (rfl : execute (returnCode 56#64 4) (afterCopy s) = complete s) final.live
  exact ⟨⟨a0,_,a1,a2,_,a3,a4,a5,a6⟩, ⟨r0,rfl,r1,r2,rfl,r3,r4,r5,r6⟩, copyDone.append p6⟩

end Crypto.BlsFp2MulNr.X86_64
