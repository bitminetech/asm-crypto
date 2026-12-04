import Models.RISCV64SailRun
import Proofs.RISCV64.Scheduling

/-! A symbolic memory schedule can resume the Sail machine between steps.
The finite RAM image below is an existence construction for arbitrary symbolic
schedules. It preserves the register map and all other Sail machine fields. -/

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions

/-- Enumerate the entire RV64 address space for a mathematical RAM witness.
Practical resumes can provide any RAM map satisfying the same relation. -/
def resumeRAM (m : Machine) (memory : Memory) : Machine :=
  let bytes := (List.range (2 ^ 64)).map fun n => (n, memory.read8 (BitVec.ofNat 64 n))
  { m with mem := Std.ExtHashMap.ofList bytes }

set_option maxRecDepth 4096 in
theorem resumeRAM_agrees (m : Machine) (memory : Memory) :
    RAMAgrees memory (resumeRAM m memory) := by
  intro a _
  let bytes := (List.range (2 ^ 64)).map fun n => (n, memory.read8 (BitVec.ofNat 64 n))
  have hd : bytes.Pairwise (fun u v => (u.1 == v.1) = false) := by
    change ((List.range (2 ^ 64)).map _).Pairwise _
    rw [List.pairwise_map]
    refine (List.nodup_range (n := 2 ^ 64)).imp ?_
    intro a b neq
    exact beq_eq_false_iff_ne.mpr neq
  have hm : (a.toNat, memory.read8 a) ∈ bytes := by
    apply List.mem_map.mpr
    exact ⟨a.toNat, List.mem_range.mpr a.isLt, by simp⟩
  change (Std.ExtHashMap.ofList bytes)[a.toNat]? = some (memory.read8 a)
  exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true a.toNat) hd hm

theorem resumeRAM_registers (m : Machine) (s : CPU) (memory : Memory)
    (view : RegistersAgree m s) : StateAgrees (resumeRAM m memory) (s.write memory) := by
  refine ⟨⟨view.pc, ?_⟩, resumeRAM_agrees _ _⟩
  exact view.gprs

/-- A compressed image certificate needs its two fetched bytes. The upper
word bytes are required only when Sail decodes a 32-bit instruction. -/
theorem decodeFetched_of_image_prefix {m : Machine} {memory : Memory} {pc : Addr}
    {read : Nat → BitVec 8} {off limit bytes : Nat} {ast : instruction}
    (lo : memory.read16 pc = (read (off + 1)).append (read off))
    (full : bytes = 4 → memory.read32 pc = littleWord read off)
    (certificate : decodeResult m read off limit = some (bytes, .ok ast m)) :
    decodeFetched m (instructionBits memory pc) = some (bytes, .ok ast m) := by
  change memory.read16 pc = (read (off + 1) ++ read off) at lo
  have tag : isRVC (read (off + 1) ++ read off) =
      !((read (off + 1) ++ read off).setWidth 2 == 3#2) := rfl
  by_cases fits : off % 2 = 0 ∧ off + 2 ≤ limit
  · by_cases long : (read (off + 1) ++ read off).setWidth 2 = 3#2
    · by_cases fitsWord : off + 4 ≤ limit
      · have size : 4 = bytes := by
          simpa [decodeResult, fits, long, fitsWord] using
            congrArg (Option.map Prod.fst) certificate
        exact decodeFetched_of_image lo (full size.symm) certificate
      · simp [decodeResult, fits, long, fitsWord] at certificate
    · simpa [decodeResult, fits, long, instructionBits, lo, tag, decodeFetched] using certificate
  · simp [decodeResult, fits] at certificate

/-- An upstream compressed redirection preserves the successful base
retirement theorem, including memory and platform-register agreement. -/
theorem RetiresTo.of_expansion {m : Machine} {s after : CPU}
    {bytes : Nat} {i expanded : instruction} (h : RegistersAgree m s)
    (redirect : (executeSupported i).run (setNextPC m (s.advance bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (s.advance bytes).pc))
    (terminal : NoRedirect (setNextPC m (s.advance bytes).pc) expanded)
    (retires : RetiresTo m bytes expanded after) : RetiresTo m bytes i after := by
  obtain ⟨out, step, view, sys⟩ := retires
  refine ⟨out, ?_, view, sys⟩
  rw [retireScalar_of_expansion m s h bytes i expanded redirect terminal]
  exact step

theorem sha_load_noRedirect (m : Machine) (s : CPU) (view : StateAgrees m s)
    (dst base : Reg) (imm : BitVec 12) (w : Width) :
    let a := s.reg base + imm.signExtend 64
    BareMachine m → ScalarDataRAM m a w.bytes → PhysicalRAM m a w.bytes (.Load .Data) →
    (within_mmio_readable (.Physaddr a) w.bytes).run m = .ok false m →
    s.mem.canRead a w.bytes = true →
    NoRedirect m (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, w == .byte, w.bytes))) := by
  intro a bare geometry physical ordinary allowed
  have effect := execute_LOAD_RAM m s base dst imm w bare view.regs view.ram
    geometry physical ordinary allowed
  cases w <;> exact noRedirect_of_success effect

theorem sha_store_noRedirect (m : Machine) (s : CPU) (view : StateAgrees m s)
    (src base : Reg) (imm : BitVec 12) (w : Width) :
    let a := s.reg base + imm.signExtend 64
    BareMachine m → ScalarDataRAM m a w.bytes → PhysicalRAM m a w.bytes (.Store .Data) →
    (within_mmio_writable (.Physaddr a) w.bytes).run m = .ok false m →
    NoRedirect m (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, w.bytes))) := by
  intro a bare geometry physical ordinary
  obtain ⟨out, effect, _, _⟩ := execute_STORE_RAM m s base src imm w bare view.regs view.ram
    geometry physical ordinary
  cases w <;> exact noRedirect_of_success effect

/-- Physical fetch parameters and the decoded AST for one symbolic transition.
The retirement witness relates the real Sail final registers and RAM to the
same symbolic successor used to produce the trace. -/
structure ScheduledStep (m : Machine) (s after : CPU) (ast : instruction) : Prop where
  bare : BareMachine m
  aligned : Sail.BitVec.access s.pc 0 = 0#1
  compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m
  grants : FetchGrants s.mem m s.pc
  decode : ∃ bytes, decodeFetched m (instructionBits s.mem s.pc) =
    some (bytes, .ok ast m) ∧ RetiresTo m bytes ast after

theorem ScheduledStep.run {m : Machine} {s after : CPU} {ast : instruction}
    (view : StateAgrees m s) (step : ScheduledStep m s after ast) :
    ∃ out, stepScalar.run m = .ok (some ast) out ∧
      StateAgrees out after ∧ SystemRegistersAgree m out := by
  obtain ⟨bytes, decoded, out, retired, final, sys⟩ := step.decode
  have fetched := fetch_RAM m s.mem s.pc view.regs.pc step.aligned step.compressed
    step.bare view.ram step.grants
  exact ⟨out, stepScalar_of_fetch fetched decoded step.compressed retired, final, sys⟩

/-- A Sail run under external memory resumes records each actual decoded
instruction. Its CPU indices identify the symbolic states that supplied RAM
to the environment between actual Sail steps. -/
inductive ScheduledRun {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (instruction × List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : ScheduledRun env tick m s [] m s
  | cons {tick : Nat} {m next out : Machine} {s after final : CPU}
      {ast : instruction} {event : List Access} {rest : List (instruction × List Access)}
      (head : stepScalar.run (resumeRAM m (env.advance tick s)) = .ok (some ast) next)
      (tail : ScheduledRun env (tick + 1) next after rest out final) :
      ScheduledRun env tick m s ((ast, event) :: rest) out final

/-- Platform and decode evidence along a particular linked call. Requiring this
only on the scheduled path allows placement constraints to depend on the live
arguments, stack, and linker layout. -/
inductive CertifiedSchedule (Step : CPU → List Access → CPU → Prop)
    {P : Addr → Prop} (env : MemorySchedule P)
    (config : Machine) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : CertifiedSchedule Step env config tick s [] s
  | cons {tick : Nat} {s next out : CPU} {event : List Access} {events : List (List Access)}
      (head : Step (s.write (env.advance tick s)) event next)
      (sail : ∀ m, SystemRegistersAgree config m → StateAgrees m (s.write (env.advance tick s)) →
        ∃ ast, ScheduledStep m (s.write (env.advance tick s)) next ast)
      (tail : CertifiedSchedule Step env config (tick + 1) next events out) :
      CertifiedSchedule Step env config tick s (event :: events) out

  | consRun {tick : Nat} {s next out : CPU} {event : List Access} {events : List (List Access)}
      (head : Step (s.write (env.advance tick s)) event next)
      (sail : ∀ m, SystemRegistersAgree config m → StateAgrees m (s.write (env.advance tick s)) →
        ∃ ast after, stepScalar.run m = .ok (some ast) after ∧ StateAgrees after next ∧
          SystemRegistersAgree m after)
      (tail : CertifiedSchedule Step env config (tick + 1) next events out) :
      CertifiedSchedule Step env config tick s (event :: events) out

/-- Lift a certified symbolic schedule to the actual Sail fetch, decode
and retirement loop. The recorded events are in the same order and the final
symbolic PC, registers, and mapped memory are related to the Sail machine. -/
theorem CertifiedSchedule.run {Step : CPU → List Access → CPU → Prop} {P : Addr → Prop} {env : MemorySchedule P}
    {config : Machine} {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : CertifiedSchedule Step env config tick s events out) {m : Machine} (configured : SystemRegistersAgree config m)
    (view : StateAgrees m s) :
    ∃ actual trace, ScheduledRun env tick m s trace actual out ∧
      trace.map Prod.snd = events ∧ StateAgrees actual out ∧ SystemRegistersAgree m actual := by
  induction path generalizing m with
  | nil tick s => exact ⟨m, [], .nil tick m s, rfl, view, fun _ _ => rfl⟩
  | @cons tick s next out event events head sail tail ih =>
    let resumed := resumeRAM m (env.advance tick s)
    have related : StateAgrees resumed (s.write (env.advance tick s)) :=
      resumeRAM_registers m s (env.advance tick s) view.regs
    have envRegs : SystemRegistersAgree m resumed := fun _ _ => rfl
    obtain ⟨ast, checked⟩ := sail resumed (configured.trans envRegs) related
    obtain ⟨nextMachine, executed, nextView, stable⟩ := checked.run related
    obtain ⟨actual, trace, tailRun, tailTrace, finalView, finalRegs⟩ := ih ((configured.trans envRegs).trans stable) nextView
    refine ⟨actual, (ast, event) :: trace, .cons executed tailRun, ?_, finalView, ?_⟩
    · simp [tailTrace]
    · exact envRegs.trans
        (stable.trans finalRegs)

  | @consRun tick s next out event events head sail tail ih =>
    let resumed := resumeRAM m (env.advance tick s)
    have related : StateAgrees resumed (s.write (env.advance tick s)) :=
      resumeRAM_registers m s (env.advance tick s) view.regs
    have envRegs : SystemRegistersAgree m resumed := fun _ _ => rfl
    obtain ⟨ast, nextMachine, executed, nextView, stable⟩ :=
      sail resumed (configured.trans envRegs) related
    obtain ⟨actual, trace, tailRun, tailTrace, finalView, finalRegs⟩ :=
      ih ((configured.trans envRegs).trans stable) nextView
    exact ⟨actual, (ast, event) :: trace, .cons executed tailRun,
      by simp [tailTrace], finalView, envRegs.trans (stable.trans finalRegs)⟩

end Crypto.RISCV64.SailPort
