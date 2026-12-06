import Proofs.Ed25519ScalarReduce.X86Calls

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (DataGrants instructionAllowed allowed_form)
open Crypto.X86_64 (linear)
open Crypto.X86_64.LocalReplay (Replay checkFragment fragment_replay loaded)

theorem entry_sites :
    checkFragment image 0 (setup ++ mulLowerArgs) = true ∧
    checkFragment image 117 mulUpperArgs = true ∧
    checkFragment image 139 addArgs = true ∧
    checkFragment image 160 finalArgs = true ∧
    checkFragment image 215 release = true := by
  decide +kernel

theorem lift_entry {base : Val} {authority : Crypto.Baseline.Authority} {s out : Cpu} {ops : List Instr} {events}
    (run : Replay image base authority s ops events out) :
    LinkedRun base authority s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched legal seen permits _ tail =>
    exact .step (r := Text.entry) live fetched (.ordinary legal) ((observes_local legal).trans seen) permits tail

theorem Invocation.entry_fragment {base : Val} (call : Invocation base) {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment image off ops = true) (cursor : s.rip = base + BitVec.ofNat 64 off)
    (imageLoaded : loaded image base s) (data : DataGrants call.authority ops s)
    (live : (execute ops s).ms = none) :
    ∃ events, LinkedRun base call.authority s events (execute ops s) ∧ events.length = ops.length := by
  have code := call.code_rights .entry
  have rights : Crypto.Poly1305.X86_64.CodeAuthority image base call.authority :=
    ⟨code.code, code.separate⟩
  obtain ⟨events, replay⟩ := fragment_replay checked cursor imageLoaded rights data live
  exact ⟨events, lift_entry replay, replay.event_count⟩

def extent (ops : List Instr) : Nat := (ops.map Instr.len).sum

private def linearScalar (i : Instr) : Bool := instructionAllowed i.op && linear i

theorem linear_rip (ops : List Instr) (s : Cpu) (known : ops.all linearScalar = true)
    (live : (execute ops s).ms = none) : (execute ops s).rip = s.rip + BitVec.ofNat 64 (extent ops) := by
  induction ops generalizing s with
  | nil => simp [extent, execute]
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, linearScalar] at known
    let mid := step i s
    have initial : s.ms = none := Crypto.Poly1305.X86_64.execute_live_before (i :: rest) s live
    have continues : mid.ms = none := Crypto.Poly1305.X86_64.execute_live_before rest mid live
    have first := (allowed_form known.1.1).next_pc initial continues known.1.2
    have last := ih mid known.2 live
    change (execute rest mid).rip = _
    rw [last, show mid.rip = s.rip + BitVec.ofNat 64 i.len from first]
    simp [extent, BitVec.ofNat_add, BitVec.add_assoc]

theorem prefix_rip (s : Cpu) (live : (execute (setup ++ mulLowerArgs) s).ms = none) :
    (execute (setup ++ mulLowerArgs) s).rip = s.rip + 112 :=
  linear_rip _ _ (by decide +kernel) live

theorem middle_rip (s : Cpu) :
    ((execute mulUpperArgs s).ms = none → (execute mulUpperArgs s).rip = s.rip + 17) ∧
    ((execute addArgs s).ms = none → (execute addArgs s).rip = s.rip + 16) ∧
    ((execute finalArgs s).ms = none → (execute finalArgs s).rip = s.rip + 50) :=
  ⟨linear_rip _ _ (by decide +kernel), linear_rip _ _ (by decide +kernel), linear_rip _ _ (by decide +kernel)⟩

end Crypto.Ed25519.ScalarReduce.X86_64
