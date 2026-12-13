import Proofs.Ed25519Verify.RISCV64Cursor
import Proofs.Ed25519Sub.RISCV64Ambient
import Proofs.Ed25519Sign.RISCV64ScalarSchedule

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained Environment Run)
open Crypto.Ed25519.Sub.RISCV64 (SameAddress path_public)
open Crypto.Ed25519.Sub.RISCV64.Standard (callScope scheduledSub Result SailEnvironment sailTransfer)
open Crypto.Ed25519.Sign.RISCV64 (convertPoly)

structure SubPlacement (base : Addr) (call : Crypto.Ed25519.Sub.RISCV64.Standard.Invocation base) where
  code : ChunkCodePlacement Crypto.Ed25519.Sub.RISCV64.instructions base call.cpu.mem
  suffix : call.cpu.mem.read16 (base + 198#64) = 0x0001
  preserveExec : ∀ (env : call.Environment) tick cpu,
    cpu.mem.canExec base (Crypto.Keccak256.byteLength Crypto.Ed25519.Sub.RISCV64.instructions + 2) = true →
    (env.schedule.advance tick cpu).canExec base (Crypto.Keccak256.byteLength Crypto.Ed25519.Sub.RISCV64.instructions + 2) = true
  ram : ∀ p, (callScope base call.cpu).protected p → RAMWindow p 1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem sub_pair {base : Addr} {scopeL scopeR : BorrowScope}
    (a b : Crypto.Ed25519.Sub.RISCV64.Standard.Invocation base) (same : SameAddress a.cpu b.cpu)
    (heldL : Contained (callScope base a.cpu) scopeL) (heldR : Contained (callScope base b.cpu) scopeR)
    (posL : SubPlacement base a) (posR : SubPlacement base b)
    (envL : Environment scopeL) (envR : Environment scopeR) (tickL tickR : Nat)
    (m n : Machine) (boardL : ScalarBoard m) (boardR : ScalarBoard n)
    (stateL : StateAgrees m a.cpu) (stateR : StateAgrees n b.cpu) :
    ∃ outL outR nextL nextR events,
      Progress scopeL envL tickL m a.cpu events nextL outL ∧ Progress scopeR envR tickR n b.cpu events nextR outR ∧
      Result a outL ∧ Result b outR ∧ events.length ≤ 55 ∧
      (∀ p, scopeL.protected p → ¬(callScope base a.cpu).exclusive p → outL.mem.cells p = a.cpu.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(callScope base b.cpu).exclusive p → outR.mem.cells p = b.cpu.mem.cells p) := by
  let l := heldL.environment envL tickL
  let r := heldR.environment envR tickR
  let ea : a.Environment := ⟨l.schedule, l.event, l.permitted⟩
  let eb : b.Environment := ⟨r.schedule, r.event, r.permitted⟩
  let la : SailEnvironment a := ⟨ea, m, boardL, stateL, posL.code, posL.suffix, posL.preserveExec ea, posL.ram⟩
  let lb : SailEnvironment b := ⟨eb, n, boardR, stateR, posR.code, posR.suffix, posR.preserveExec eb, posR.ram⟩
  obtain ⟨outL, p1, p2, p3, cutsL, pathL, bound, valL, ownL⟩ := scheduledSub a ea
  obtain ⟨outR, q1, q2, q3, cutsR, pathR, _, valR, ownR⟩ := scheduledSub b eb
  obtain ⟨nextL, ranL, agreeL, sysL⟩ := sailTransfer.realize la pathL
  obtain ⟨nextR, ranR, agreeR, sysR⟩ := sailTransfer.realize lb pathR
  have events := path_public cutsL cutsR same
  have runL : Run envL tickL m a.cpu (p1 ++ p2 ++ p3) nextL outL := by
    have run : Run l 0 m a.cpu (p1 ++ p2 ++ p3) nextL outL := convertPoly ranL
    simpa only [Nat.add_zero] using heldL.embed envL tickL run
  have runR : Run envR tickR n b.cpu (q1 ++ q2 ++ q3) nextR outR := by
    have run : Run r 0 n b.cpu (q1 ++ q2 ++ q3) nextR outR := convertPoly ranR
    simpa only [Nat.add_zero] using heldR.embed envR tickR run
  refine ⟨outL, outR, nextL, nextR, _, ⟨runL, agreeL, sysL, ?_⟩,
    ⟨events.symm ▸ runR, agreeR, sysR, ?_⟩, valL, valR, bound, ?_, ?_⟩
  · exact fun e he op ho => heldL.access (ownL e he op ho)
  · exact fun e he op ho => heldR.access (ownR e (events ▸ he) op ho)
  · intro p held outside
    exact runL.keepsCell held (fun e he op ho writing => outside ((ownL e he op ho).2.1 p writing))
  · intro p held outside
    exact runR.keepsCell held (fun e he op ho writing => outside ((ownR e he op ho).2.1 p writing))

end Crypto.Ed25519.Verify.RISCV64
