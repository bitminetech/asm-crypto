import Proofs.BlsFpAdd.X86StandardPath

namespace Crypto.BlsFpAdd.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (Replay loaded DataGrants checkFragment fragment_replay dataAccesses)

private theorem entry_checked : checkFragment x86Instructions 0 entryMoves = true := by decide +kernel

private theorem entry_data (access : Authority) (s : Cpu) : DataGrants access entryMoves s := by
  change DataGrants access [⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
    ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩, ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩,
    ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩] s
  simp (config := {decide := true}) [DataGrants, execute, dataAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess]

structure EntryGrants (base : Val) (authority : Authority) (s : Cpu) : Prop where
  code : ∀ j < Crypto.Keccak256.byteLength x86Instructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  left : ∀ j < 48, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    authority.readable (s.regs.get .rdi + BitVec.ofNat 64 j)
  right : ∀ j < 48, canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
    authority.readable (s.regs.get .rsi + BitVec.ofNat 64 j)
  constants : ∀ j < 48, canonical ((base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j) = true ∧
    authority.readable ((base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j)
  outputWrite : ∀ j < 48, canonical (s.regs.get .rdx + BitVec.ofNat 64 j) = true ∧
    authority.writable (s.regs.get .rdx + BitVec.ofNat 64 j)
  outputRead : ∀ j < 48, canonical (s.regs.get .rdx + BitVec.ofNat 64 j) = true ∧
    authority.readable (s.regs.get .rdx + BitVec.ofNat 64 j)
  link : ∀ j < 8, canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
    authority.readable (s.regs.get .rsp + BitVec.ofNat 64 j)

theorem core_grants {base : Val} {authority : Authority} {s : Cpu} (live : s.ms = none)
    (g : EntryGrants base authority s) : Grants base authority 12 (execute entryMoves s) := by
  obtain ⟨dst, left, right, stack, _, _, _⟩ := prefix_effect s live
  refine ⟨g.code, ?_, ?_, g.constants, ?_, ?_, ?_⟩
  · intro _ j bound; simpa only [inputAddr, left] using g.left j bound
  · intro _ j bound; simpa only [rightAddr, right] using g.right j bound
  · intro j bound; simpa only [resultAddr, dst] using g.outputWrite j bound
  · intro j bound; simpa only [resultAddr, dst] using g.outputRead j bound
  · intro j bound; simpa only [stackAddr, stack] using g.link j bound

theorem entry_path {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base) (image : loaded x86Instructions base s) (live : s.ms = none)
    (entry : CodeAuthority x86Instructions base authority)
    (grants : EntryGrants base authority s) :
    ∃ events, Replay x86Instructions base authority s fullCode events (execute fullCode s) := by
  obtain ⟨_, _, _, _, mem, active, atPC⟩ := prefix_effect s live
  obtain ⟨frontEvents, front⟩ := fragment_replay entry_checked (by simpa using pc) image entry
    (entry_data authority s) active
  have loadedCore : loaded x86Instructions base (execute entryMoves s) := by
    intro j inside
    change UInt8.ofBitVec ((execute entryMoves s).mem.read (base + BitVec.ofNat 64 j)) = _
    rw [mem]
    exact image j inside
  obtain ⟨backEvents, back⟩ := path (by rw [atPC, pc]) loadedCore active (core_grants live grants) entry.separate
  refine ⟨frontEvents ++ backEvents, ?_⟩
  simpa only [fullCode, program, execute, List.foldl_append] using front.append back

private theorem prefix_events {base : Val} {authority : Authority} {s out : Cpu}
    {events : List Crypto.X86_64.Event} (run : Replay x86Instructions base authority s entryMoves events out) :
    events = [(s.rip, ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩, []),
      (s.rip + 3#64, ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩, []),
      (s.rip + 6#64, ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩, []),
      (s.rip + 9#64, ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩, [])] := by
  change Replay x86Instructions base authority s
    [⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
     ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩,
     ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩,
     ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩] events out at run
  cases run with
  | step live1 fetch1 form1 obs1 grant1 run1 =>
    cases run1 with
    | step live2 fetch2 form2 obs2 grant2 run2 =>
      cases run2 with
      | step live3 fetch3 form3 obs3 grant3 run3 =>
        cases run3 with
        | step live4 fetch4 form4 obs4 grant4 run4 =>
          cases run4
          simp only [dataAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, List.nil_append, Option.some.injEq] at obs1 obs2 obs3 obs4
          subst_vars
          simp (config := {decide := true}) [Crypto.Poly1305.X86_64.step_mov, live1, live2, live3,
            Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
            Value.writeView, BitVec.add_assoc]

private theorem replay_split {base : Val} {authority : Authority} {s out : Cpu}
    {front back : List Instr} {events : List Crypto.X86_64.Event}
    (run : Replay x86Instructions base authority s (front ++ back) events out) :
    ∃ first last, events = first ++ last ∧
      Replay x86Instructions base authority s front first (execute front s) ∧
      Replay x86Instructions base authority (execute front s) back last out := by
  induction front generalizing s events with
  | nil => exact ⟨[], events, rfl, .nil _, run⟩
  | cons i rest ih =>
    cases run with
    | step live fetch form seen grant later =>
      obtain ⟨first, last, joined, before, after⟩ := ih later
      exact ⟨_, last, by rw [joined]; rfl, .step live fetch form seen grant before, after⟩

structure EntryPublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  left : s.regs.get .rdi = t.regs.get .rdi
  right : s.regs.get .rsi = t.regs.get .rsi
  result : s.regs.get .rdx = t.regs.get .rdx
  stack : s.regs.get .rsp = t.regs.get .rsp

theorem entry_public {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {left right : List Crypto.X86_64.Event}
    (one : Replay x86Instructions base a s fullCode left outS)
    (two : Replay x86Instructions base b t fullCode right outT)
    (liveS : s.ms = none) (liveT : t.ms = none) (same : EntryPublic s t)
    (pc : s.rip = base) : left = right := by
  change Replay x86Instructions base a s (entryMoves ++ code) left outS at one
  change Replay x86Instructions base b t (entryMoves ++ code) right outT at two
  obtain ⟨frontS, backS, wholeS, prefixS, coreS⟩ := replay_split one
  obtain ⟨frontT, backT, wholeT, prefixT, coreT⟩ := replay_split two
  have frontEq : frontS = frontT := by rw [prefix_events prefixS, prefix_events prefixT, same.pc]
  obtain ⟨ds, ls, rs, ss, _, _, ps⟩ := prefix_effect s liveS
  obtain ⟨dt, lt, rt, st, _, _, pt⟩ := prefix_effect t liveT
  have address : SameAddress (execute entryMoves s) (execute entryMoves t) 12 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ps, pt, same.pc]
    · intro _; exact ⟨by simpa only [inputAddr, ls, lt] using same.left,
        by simpa only [rightAddr, rs, rt] using same.right⟩
    · simpa only [resultAddr, ds, dt] using same.result
    · simpa only [stackAddr, ss, st] using same.stack
  have backEq := public_trace coreS coreT address (by rw [ps, pc])
  rw [wholeS, wholeT, frontEq, backEq]

#print axioms entry_public
#print axioms entry_path
end Crypto.BlsFpAdd.X86_64.Standard
