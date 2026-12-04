import Proofs.AES128GHASH.X86.PublicSplit

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (copyByte copySteps copyByte_step copyByte_empty)

theorem run_body_encodings (ops : List BodyInstruction) (s : Cpu) :
    execute (ops.map BodyInstruction.encoded) s = run ops s := by
  simp only [execute, run, List.foldl_map]

private theorem latch_checked : checkFragment 0xc9 latch = true := by decide +kernel

private theorem latch_data_empty (s : Cpu) : dataTrace latch s = [] := rfl

private theorem arithmetic_pc (s : Cpu) (live : s.ms = none) :
    (run bodyInstructions s).rip = s.rip + 66#64 := (body_effect s live).2.2.2

attribute [local irreducible] execute run dataTrace bodyTrace bodyInstructions

theorem cycle_public {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {eventsS eventsT : List Event} (pc : s.rip = t.rip)
    (left : Replay base a s cycleCode eventsS outS) (right : Replay base b t cycleCode eventsT outT) :
    eventsS = eventsT := by
  obtain ⟨frontS, backS, joinedS, lBody, lLatch⟩ := left.split (front := bodyInstructions.map BodyInstruction.encoded) (back := latch)
  obtain ⟨frontT, backT, joinedT, rBody, rLatch⟩ := right.split (front := bodyInstructions.map BodyInstruction.encoded) (back := latch)
  have front : frontS = frontT := by
    rw [replay_body_trace (ops := bodyInstructions) lBody, replay_body_trace (ops := bodyInstructions) rBody, pc]
  have liveS : s.ms = none := by
    unfold bodyInstructions at lBody
    exact lBody.current_live
  have liveT : t.ms = none := by
    unfold bodyInstructions at rBody
    exact rBody.current_live
  have following : (run bodyInstructions s).rip = (run bodyInstructions t).rip := by
    rw [arithmetic_pc s liveS, arithmetic_pc t liveT, pc]
  have back : backS = backT := by
    rw [run_body_encodings] at lLatch rLatch
    exact fragment_public latch_checked following
      ((latch_data_empty _).trans (latch_data_empty _).symm) lLatch rLatch
  rw [joinedS, joinedT, front, back]


end AES128GHASH.X86_64
