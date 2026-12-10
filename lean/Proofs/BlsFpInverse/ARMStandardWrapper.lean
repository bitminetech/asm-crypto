import Proofs.BlsFpInverse.ARMStandardLinked

namespace Crypto.BlsFpInverse.ARM64.Standard

open Crypto.BlsFpInverse.Standard

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64
  (Replay routineImage decodeAt checkStraightLine checkStraightLine_permitted fragment_replay)

def wrapperImage := routineImage arm64Instructions

abbrev Checked (off : Nat) (ops : List Instr) := checkStraightLine wrapperImage off ops = true

def exit : List Instr := wrapperCode.drop 12


theorem exit_checked : Checked 48 exit := by decide +kernel

theorem call_checked : decodeAt wrapperImage 44 = some powerCall := by decide +kernel

theorem wrapper_fragment {base : Address} {s : State} {off : Nat} {ops : List Instr}
    (checked : Checked off ops) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .inverse).CodeLoaded s.mem) (live : (runDecoded ops s).status = .Running) :
    ∃ trace, Replay (imageAt base .inverse) s ops trace (runDecoded ops s) ∧
      LinkedExecution (imageAt base) s trace (runDecoded ops s) := by
  obtain ⟨trace, replay⟩ := fragment_replay checked pc loaded live
  exact ⟨trace, replay, replay_linked (routine := Image.inverse) replay (checkStraightLine_permitted checked)⟩

private theorem wrapper_fetch {base : Address} {s : State} {off : Nat} {op : Instr}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt wrapperImage off = some op) :
    (imageAt base .inverse).fetch s.pc = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change ((wrapperImage base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rw [relative]
  exact decoded

theorem wrapper_step {base : Address} {s : State} {off : Nat} {op : Instr}
    (allowed : Operation op) (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt wrapperImage off = some op) (loaded : (imageAt base .inverse).CodeLoaded s.mem)
    (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have declared := wrapper_fetch pc fits decoded
  exact .step (routine := Image.inverse) allowed live declared
    (loaded_fetch_of_fetch loaded declared) (.nil _ next)

private theorem nop_pure : Crypto.ARM64.Linked.PureOperation .nop := by
  constructor <;> intro s <;> cases s <;> rfl

private def prefixOps : List Instr := Crypto.HMACSHA256.ARM64.saveCode 96#64 ++ setup.take 2

private theorem entry_split : enter = prefixOps ++ [.nop, .nop] := by decide +kernel

private theorem prefix_checked : Checked 0 prefixOps := by decide +kernel

private theorem add_nop {base : Address} {s : State} {off : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt wrapperImage off = some .nop)
    (loaded : (imageAt base .inverse).CodeLoaded s.mem) (live : s.status = .Running) :
    Replay (imageAt base .inverse) s [.nop] [instructionObservation .nop s] (execute .nop s) ∧
    LinkedExecution (imageAt base) s [instructionObservation .nop s] (execute .nop s) := by
  have here := wrapper_fetch pc fits decoded
  exact ⟨.step live here (loaded_fetch_of_fetch loaded here) (.nil _ live),
    wrapper_step (.pure nop_pure) pc fits decoded loaded live live⟩


private theorem add_entry_nops {base : Address} {s mid : State} {ops : List Instr}
    {events : List InstructionObservation}
    (front : Replay (imageAt base .inverse) s ops events mid)
    (path : LinkedExecution (imageAt base) s events mid)
    (pc : mid.pc = base + 36#64) (loaded : (imageAt base .inverse).CodeLoaded s.mem)
    (live : mid.status = .Running) :
    ∃ trace, Replay (imageAt base .inverse) s (ops ++ [.nop, .nop]) trace
      (execute .nop (execute .nop mid)) ∧
      LinkedExecution (imageAt base) s trace (execute .nop (execute .nop mid)) := by
  have next : (execute .nop mid).pc = base + BitVec.ofNat 64 40 := by
    change mid.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  obtain ⟨one, nop1⟩ := add_nop (off := 36) pc (by decide) (by decide +kernel) (path.keeps_code loaded) live
  obtain ⟨two, nop2⟩ := add_nop (off := 40) next (by decide) (by decide +kernel) ((path.append nop1).keeps_code loaded) live
  exact ⟨_, front.append (one.append two), path.append (nop1.append nop2)⟩

private theorem two_nops_live (m : State) :
    (runDecoded [.nop, .nop] m).status = m.status := by cases m <;> rfl

private theorem two_nops_pc (m : State) :
    (runDecoded [.nop, .nop] m).pc = (m.pc + 4#64) + 4#64 := by cases m <;> rfl

private theorem prefix_live (s : State) (grants : EntryGrants s) (live : s.status = .Running) :
    (runDecoded prefixOps s).status = .Running := by
  have whole : (runDecoded enter s).status = .Running := by rw [entry_effect s grants]; exact live
  rw [entry_split, Crypto.Poly1305.ARM64.run_append, two_nops_live] at whole
  exact whole

private theorem prefix_pc {base : Address} {s : State} (entry : s.pc = base) (grants : EntryGrants s) :
    (runDecoded prefixOps s).pc = base + 36#64 := by
  have atEnd : (runDecoded enter s).pc = s.pc + 44#64 := by rw [entry_effect s grants]; rfl
  rw [entry_split, Crypto.Poly1305.ARM64.run_append, two_nops_pc] at atEnd
  have cancel (a b : Address) (h : (a + 4#64) + 4#64 = b + 44#64) : a = b + 36#64 := by bv_omega
  exact cancel _ _ (atEnd.trans (congrArg (· + 44#64) entry))

theorem entry_replay {base : Address} {s : State}
    (pc : s.pc = base) (loaded : (imageAt base .inverse).CodeLoaded s.mem)
    (grants : EntryGrants s) (live : s.status = .Running) :
    ∃ events, Replay (imageAt base .inverse) s enter events (runDecoded enter s) ∧
      LinkedExecution (imageAt base) s events (runDecoded enter s) := by
  have midLive := prefix_live s grants live
  obtain ⟨_, front, path⟩ :=
    wrapper_fragment prefix_checked (by simpa only [BitVec.add_zero] using pc) loaded midLive
  rw [entry_split, Crypto.Poly1305.ARM64.run_append]
  exact add_entry_nops front path (prefix_pc pc grants) loaded midLive

end Crypto.BlsFpInverse.ARM64.Standard
