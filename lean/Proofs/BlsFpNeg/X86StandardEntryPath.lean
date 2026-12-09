import Proofs.BlsFpNeg.X86StandardActualPath

namespace Crypto.BlsFpNeg.X86_64.Standard.ActualRules
open X86 Crypto.Baseline
open Crypto.BlsFpNeg.X86_64.Standard
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64 (DataByte)
open Crypto.Keccak256 (byteLength)

structure EntryGrants (base : Val) (authority : Authority) (s : Cpu) : Prop where
  code : ∀ j < byteLength imageInstructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  input : ∀ j < 48, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    authority.readable (s.regs.get .rdi + BitVec.ofNat 64 j)
  constants : ∀ j < 48, canonical ((base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j) = true ∧
    authority.readable ((base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j)
  output : ∀ j < 48, canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
    authority.writable (s.regs.get .rsi + BitVec.ofNat 64 j)
  link : ∀ j < 8, canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
    authority.readable (s.regs.get .rsp + BitVec.ofNat 64 j)

theorem core_grants {base : Val} {authority : Authority} {s : Cpu} (live : s.ms = none)
    (g : EntryGrants base authority s) : Grants base authority (execute entryMoves s) := by
  obtain ⟨dst, src, stack, _, _, _⟩ := prefix_effect s live
  refine ⟨g.code, ?_, g.constants, ?_, ?_⟩
  · simpa only [inputAddr, src] using g.input
  · simpa only [resultAddr, dst] using g.output
  · simpa only [stackAddr, stack] using g.link

private def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩

private theorem move_state (s : Cpu) (live : s.ms = none) (dst src : GPR) :
    let out := step (move dst src) s
    out.ms = none ∧ out.mem = s.mem ∧ out.rip = s.rip + 3#64 := by
  simp (config := {decide := true}) [move, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView]

private theorem move_replay {base : Val} {authority : Authority} (s : Cpu) (off : Nat)
    (dst src : GPR) (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded imageInstructions base s)
    (code : ∀ j < byteLength imageInstructions,
      canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j))
    (decoded : decodeAt imageInstructions off = some (move dst src))
    (bound : off + 3 ≤ byteLength imageInstructions) (fits : off < 2^64)
    (supported : Crypto.BlsFpNeg.X86_64.supported (move dst src) = true) :
    ∃ events, Replay imageInstructions base authority s [move dst src] events (step (move dst src) s) := by
  have form : Crypto.BlsFpNeg.X86_64.LocalForm (move dst src) := by
    exact Crypto.BlsFpNeg.X86_64.local_form_of supported
  have obs : Crypto.BlsFpNeg.X86_64.localAccesses s (move dst src) = some [] := by
    simp [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, move]
  have rights : PermittedAccesses authority s (move dst src) [] := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨j, hj, rfl⟩
      change j < 3 at hj
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code _ (by omega)
    · simp
  exact ⟨_, .step live (fetch_loaded image pc fits decoded) form obs rights (.nil _)⟩

private theorem replay_append {base : Val} {authority : Authority} {s mid out : Cpu}
    {xs ys : List Instr} {a b : List Crypto.X86_64.Event}
    (first : Replay imageInstructions base authority s xs a mid)
    (last : Replay imageInstructions base authority mid ys b out) :
    Replay imageInstructions base authority s (xs ++ ys) (a ++ b) out := by
  induction first with
  | nil => simpa using last
  | step live fetch form seen grant rest ih =>
    exact .step live fetch form seen grant (ih last)

set_option maxRecDepth 8192 in
theorem prefix_path {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base) (image : loaded imageInstructions base s) (live : s.ms = none)
    (code : ∀ j < byteLength imageInstructions,
      canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)) :
    ∃ events, Replay imageInstructions base authority s entryMoves events (execute entryMoves s) := by
  let a := step (move .rax .rdi) s
  let b := step (move .rdi .rsi) a
  obtain ⟨liveA, memA, pcA⟩ := move_state s live .rax .rdi
  have imageA : loaded imageInstructions base a := by
    intro j hj
    change UInt8.ofBitVec (a.mem.read (base + BitVec.ofNat 64 j)) = _
    rw [show a.mem = s.mem from memA]
    exact image j hj
  have atA : a.rip = base + 3#64 := by rw [show a.rip = s.rip + 3#64 from pcA, pc]
  obtain ⟨liveB, memB, pcB⟩ := move_state a liveA .rdi .rsi
  have imageB : loaded imageInstructions base b := by
    intro j hj
    change UInt8.ofBitVec (b.mem.read (base + BitVec.ofNat 64 j)) = _
    rw [show b.mem = a.mem from memB]
    exact imageA j hj
  have atB : b.rip = base + 6#64 := by
    rw [show b.rip = a.rip + 3#64 from pcB, atA]
    simp [BitVec.add_assoc]
  obtain ⟨e0, p0⟩ := move_replay s 0 .rax .rdi live (by simpa using pc) image code
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨e1, p1⟩ := move_replay a 3 .rdi .rsi liveA (by simpa using atA) imageA code
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨e2, p2⟩ := move_replay b 6 .rsi .rax liveB (by simpa using atB) imageB code
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨(e0 ++ e1) ++ e2, ?_⟩
  simpa [entryMoves, move, execute, a, b, List.append_assoc] using replay_append (replay_append p0 p1) p2

theorem entry_path {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base) (image : loaded imageInstructions base s) (live : s.ms = none)
    (g : EntryGrants base authority s) (wx : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay imageInstructions base authority s fullCode events (execute fullCode s) := by
  obtain ⟨_, _, _, mem, active, atPC⟩ := prefix_effect s live
  obtain ⟨frontEvents, front⟩ := prefix_path pc image live g.code
  have coreImage : loaded imageInstructions base (execute entryMoves s) := by
    intro j hj
    change UInt8.ofBitVec ((execute entryMoves s).mem.read (base + BitVec.ofNat 64 j)) = _
    rw [mem]
    exact image j hj
  obtain ⟨backEvents, back⟩ := path (by rw [atPC, pc]) coreImage active (core_grants live g) wx
  refine ⟨frontEvents ++ backEvents, ?_⟩
  simpa only [fullCode, actualProgram, execute, List.foldl_append] using replay_append front back

private theorem prefix_events {base : Val} {authority : Authority} {s out : Cpu}
    {events : List Crypto.X86_64.Event} (run : Replay imageInstructions base authority s entryMoves events out) :
    events = [(s.rip, ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩, []),
      (s.rip + 3#64, ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩, []),
      (s.rip + 6#64, ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩, [])] := by
  change Replay imageInstructions base authority s
    [⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
     ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩,
     ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩] events out at run
  cases run with
  | step live1 fetch1 form1 obs1 grant1 run1 =>
    cases run1 with
    | step live2 fetch2 form2 obs2 grant2 run2 =>
      cases run2 with
      | step live3 fetch3 form3 obs3 grant3 run3 =>
        cases run3
        simp only [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
          Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
          Crypto.X86_64.operandAccess, List.nil_append, Option.some.injEq] at obs1 obs2 obs3
        subst_vars
        simp (config := {decide := true}) [Crypto.Poly1305.X86_64.step_mov, live1, live2,
          Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
          Value.writeView, BitVec.add_assoc]

private theorem replay_split {base : Val} {authority : Authority} {s out : Cpu}
    {front back : List Instr} {events : List Crypto.X86_64.Event}
    (run : Replay imageInstructions base authority s (front ++ back) events out) :
    ∃ first last, events = first ++ last ∧
      Replay imageInstructions base authority s front first (execute front s) ∧
      Replay imageInstructions base authority (execute front s) back last out := by
  induction front generalizing s events with
  | nil => exact ⟨[], events, rfl, .nil _, run⟩
  | cons i rest ih =>
    cases run with
    | step live fetch form seen grant later =>
      obtain ⟨first, last, joined, before, after⟩ := ih later
      exact ⟨_, last, by rw [joined]; rfl, .step live fetch form seen grant before, after⟩

structure EntryPublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  input : s.regs.get .rdi = t.regs.get .rdi
  result : s.regs.get .rsi = t.regs.get .rsi
  stack : s.regs.get .rsp = t.regs.get .rsp

theorem entry_public {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {left right : List Crypto.X86_64.Event}
    (one : Replay imageInstructions base a s fullCode left outS)
    (two : Replay imageInstructions base b t fullCode right outT)
    (liveS : s.ms = none) (liveT : t.ms = none) (same : EntryPublic s t)
    (pc : s.rip = base) : left = right := by
  change Replay imageInstructions base a s (entryMoves ++ actualProgram) left outS at one
  change Replay imageInstructions base b t (entryMoves ++ actualProgram) right outT at two
  obtain ⟨frontS, backS, wholeS, prefixS, coreS⟩ := replay_split one
  obtain ⟨frontT, backT, wholeT, prefixT, coreT⟩ := replay_split two
  have frontEq : frontS = frontT := by rw [prefix_events prefixS, prefix_events prefixT, same.pc]
  obtain ⟨ds, ls, ss, _, _, ps⟩ := prefix_effect s liveS
  obtain ⟨dt, lt, st, _, _, pt⟩ := prefix_effect t liveT
  have address : SameAddress (execute entryMoves s) (execute entryMoves t) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ps, pt, same.pc]
    · simpa only [inputAddr, ls, lt] using same.input
    · simpa only [resultAddr, ds, dt] using same.result
    · simpa only [stackAddr, ss, st] using same.stack
  have backEq := public_trace coreS coreT address (by rw [ps, pc])
  rw [wholeS, wholeT, frontEq, backEq]

#print axioms entry_public
#print axioms entry_path
#print axioms move_replay
end Crypto.BlsFpNeg.X86_64.Standard.ActualRules
