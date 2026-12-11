import Proofs.Ed25519FePow.X86FreshChild
import Proofs.X25519Mul.X86Public

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants Replay LocalForm execute_live_before loaded operationChecked operation_checked)
open Crypto.X86_64 (DataByte Event)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.X86_64.FieldReplay (decodeAt fetch_loaded)
open Crypto.X25519.Invert.X86_64 (shiftByCL shift_data)

def Path (base : Val) (auth : Authority) (s t : Cpu) : Prop := ∃ seen, LinkedReplay base auth s seen t

theorem Path.trans {base : Val} {auth : Authority} {s t u : Cpu}
    (first : Path base auth s t) (last : Path base auth t u) : Path base auth s u := by
  obtain ⟨front, ran⟩ := first
  obtain ⟨back, finished⟩ := last
  exact ⟨front ++ back, ran.append finished⟩

theorem Path.keepsCode {base : Val} {auth : Authority} {s t : Cpu}
    (path : Path base auth s t) {bytes : List (Array UInt8)} {address : Val}
    (rights : CodeAuthority bytes address auth) (code : loaded bytes address s) : loaded bytes address t := by
  obtain ⟨_, run⟩ := path
  exact run.keeps_code rights code

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt powerDecode instructions off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2 ^ 64) &&
      (operationChecked i.op || decide (i = powerShift)) &&
      (tail.isEmpty || Crypto.X86_64.linear i || decide (i = powerShift)) && checkFragment (off + i.len) tail

private theorem linkedForm {i : Instr} (h : operationChecked i.op = true ∨ i = powerShift) : LinkedForm i := by
  rcases h with scalar | shift
  · exact .ordinary (.localInstruction (operation_checked scalar))
  · exact .ordinary (.variableShift shift)

private theorem nextPC {i : Instr} {s : Cpu} (h : operationChecked i.op = true ∨ i = powerShift)
    (straight : Crypto.X86_64.linear i = true ∨ i = powerShift)
    (start : s.ms = none) (finish : (step i s).ms = none) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  rcases straight with straight | shift
  · rcases h with scalar | shift
    · exact (operation_checked scalar).next_pc start finish straight
    · subst i
      exact (shift_data s start).2.1
  · subst i
    exact (shift_data s start).2.1

theorem fragment_observed {base : Val} {auth : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded instructions base s)
    (entry : CodeAuthority instructions base auth) (data : DataGrants auth ops s)
    (live : (execute ops s).ms = none) :
    LinkedReplay base auth s (publicEvents ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨decoded, fits, bound⟩, shape⟩, linear⟩, rest⟩ := check
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have fetchGranted : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ auth.executable p := by
      intro p seen
      obtain ⟨j, within, rfl⟩ := seen
      change j < i.len at within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have allowed : PermittedAccesses auth s i events := ⟨fetchGranted, grants⟩
    have current := execute_live_before (i :: tail) s live
    have fetched : Fetched base s i := .wrapper (fetch_loaded code pc bound decoded)
    have one : LinkedReplay base auth s [(s.rip, i, events)] (step i s) :=
      .step current fetched (linkedForm shape) observed allowed (.nil _)
    cases tail with
    | nil =>
      simpa only [publicEvents, observed, Option.getD_some] using one
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have advance := nextPC shape (by simpa using linear) current nextLive
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at advance
      have replay := ih rest advance (one.keeps_code entry code) remaining live
      simpa only [publicEvents, observed, Option.getD_some, List.singleton_append] using one.append replay

theorem fragment_path {base : Val} {auth : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded instructions base s)
    (entry : CodeAuthority instructions base auth) (data : DataGrants auth ops s)
    (live : (execute ops s).ms = none) :
    Path base auth s (execute ops s) :=
  ⟨_, fragment_observed check pc code entry data live⟩

theorem ChildSite.args_observed {base : Val} {c : Call base} {square : Bool} {s : Cpu}
    (h : ChildSite c square s) : LinkedReplay base c.auth s (publicEvents (mulArgs square) s) (mulSite square s) := by
  refine fragment_observed (off := mulArgPC square) (ops := mulArgs square) ?_ h.pc h.wrapper c.wrapperCode ?_ ?_
  · cases square <;> decide +kernel
  · cases square <;> refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · exact (mulSite_arguments square s h.live).live

theorem ChildSite.args_path {base : Val} {c : Call base} {square : Bool} {s : Cpu}
    (h : ChildSite c square s) : Path base c.auth s (mulSite square s) := ⟨_, h.args_observed⟩

def childEventCode (square : Bool) :=
  mulArgs square ++ [Crypto.SHA512Block.X86_64.seedCall (mulDisp square)] ++ Crypto.Ed25519.FeMul.X86_64.program

private theorem childReplay_observed {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr} {seen : List Event}
    (run : Replay childInstructions base a s ops seen t) : seen = publicEvents ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ obs _ _ ih => simp only [publicEvents, obs, Option.getD_some, ih]

theorem ChildSite.child_observed {base : Val} {c : Call base} {square : Bool} {s : Cpu}
    (h : ChildSite c square s)
    (childCode : loaded childInstructions (multiplierArea base).base s) :
    LinkedReplay base c.auth s (publicEvents (childEventCode square) s) (mulOutput square s) := by
  let disp := mulDisp square
  let atCall := mulSite square s
  have ready := h.callPlacement
  have call := mulEntry_replays square base c.auth s ready
  have called : LinkedReplay base c.auth atCall (publicEvents [Crypto.SHA512Block.X86_64.seedCall disp] atCall)
      (mulEntry square s) :=
    .step ready.live (.wrapper call.fetched) (.ordinary (.directCall disp rfl)) rfl call.grant (.nil _)
  have front := h.args_observed.append called
  have child := front.keeps_code c.multiplierCode childCode
  obtain ⟨⟨events, replay⟩, _, _⟩ := mulOutput_replays ready child c.multiplierCode h.grants
  have tail := of_multiply replay
  rw [childReplay_observed replay] at tail
  unfold childEventCode
  rw [List.append_assoc, publicEvents_append, publicEvents_append]
  exact h.args_observed.append (called.append tail)

theorem ChildSite.child_path {base : Val} {c : Call base} {square : Bool} {s : Cpu}
    (h : ChildSite c square s)
    (childCode : loaded childInstructions (multiplierArea base).base s) :
    Path base c.auth s (mulOutput square s) := ⟨_, h.child_observed childCode⟩

end Crypto.Ed25519.FePow.X86_64
