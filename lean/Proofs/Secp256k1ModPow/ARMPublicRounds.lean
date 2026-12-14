import Proofs.Secp256k1ModPow.ARMPublicCycle

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

attribute [local irreducible] cycle cycleTrace

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3200000 in
theorem loop_public {base : Word} (n : Nat) (s t : Arm64.State) (fits : n ≤ 256)
    (pub : PublicLoop s t) (pc : 0 < n → s.pc = base + 96#64)
    (counter : 0 < n → s.readReg64 .x22 = BitVec.ofNat 64 (n - 1))
    (a : Ready s) (b : Ready t) (liveLeft : s.status = .Running) (bt : t.status = .Running)
    (codeS : (imageAt base .exponentiate).CodeLoaded s.mem) (codeT : (imageAt base .exponentiate).CodeLoaded t.mem)
    (mulS : (imageAt base .multiply).CodeLoaded s.mem) (mulT : (imageAt base .multiply).CodeLoaded t.mem) :
    loopTrace n s = loopTrace n t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n recur =>
    let i : Fin 256 := ⟨n, by omega⟩
    have atRound : s.pc = base + 96#64 := pc (Nat.succ_pos _)
    have indexLeft : s.readReg64 .x22 = BitVec.ofNat 64 i.val := counter (Nat.succ_pos _)
    have indexRight : t.readReg64 .x22 = BitVec.ofNat 64 i.val := pub.index.symm.trans indexLeft
    obtain ⟨one, next⟩ := cycle_public pub i atRound indexLeft indexRight a b liveLeft bt codeS codeT mulS mulT
    have left := cycle_effect s i a indexLeft
    have right := cycle_effect t i b indexRight
    have follows (more : 0 < n) : (cycle s).pc = base + 96#64 := by
      have e := left.pc
      change (cycle s).pc = (if n = 0 then s.pc + 88#64 else s.pc) at e
      rw [e, if_neg more.ne', atRound]
    have index (more : 0 < n) := left.index.trans (successor_index n more)
    have hitS := cycle_replay s i a atRound indexLeft liveLeft codeS mulS
    have hitT := cycle_replay t i b (pub.pc.symm.trans atRound) indexRight bt codeT mulT
    have rest := recur (cycle s) (cycle t) (by omega) next follows index left.ready right.ready
      (left.status.trans liveLeft) (right.status.trans bt) (hitS.keeps_code codeS) (hitT.keeps_code codeT)
      (hitS.keeps_code mulS) (hitT.keeps_code mulT)
    exact congrArg₂ List.append one rest

end Crypto.Secp256k1.ModPow.ARM64
