import Proofs.P256PointDouble.RISCVFinish

namespace Crypto.P256.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (observations callerEnter callerLeave)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Secp256r1 (Montgomery)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

def residues (p : Point Montgomery) : Point Nat := ⟨p.x.raw.val, p.y.raw.val, p.z.raw.val⟩

structure Result (s t : CPU) (p : Point Montgomery) : Prop where
  value : pointAt t (s.reg 10#5) = residues (reference p)
  stack : t.reg 2#5 = s.reg 2#5
  returns : t.pc = s.reg 1#5
  restored : ∀ i : Fin 13, t.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register

def invocationTrace (s t : CPU) : List (List Access) :=
  observations (callerEnter 320 ++ setup) s ++ observations inputCopies (openFrame s) ++
    arithmeticTrace (List.finRange 34) (loadPoint s) ++ observations outputCopies t ++
    observations (callerLeave 320) (storePoint t)

theorem execute_invocation {base : Addr} (s : CPU) (p : Point Montgomery) (c : Invocation base s)
    (raw : pointAt s (s.reg 11#5) = residues p) (link : s.reg 1#5 &&& ~~~(1#64) = s.reg 1#5) :
    ∃ t, CallSequence base (List.finRange 34) (loadPoint s) t ∧
      t.pc = base + 526#64 ∧ Native base s (invocationTrace s t) (closeFrame (storePoint t)) ∧ Result s (closeFrame (storePoint t)) p := by
  obtain ⟨initial, copied, opens, loads, prepared⟩ := prepare_invocation c
  have start := open_frame_effect s
  have coords := (loaded_coordinates s prepared.inCopy).trans (prepared.inputPreserved.trans raw)
  have x : values (loadPoint s) 0 = p.x.raw.val := congrArg Point.x coords
  have y : values (loadPoint s) 1 = p.y.raw.val := congrArg Point.y coords
  have z : values (loadPoint s) 2 = p.z.raw.val := congrArg Point.z coords
  have coefficientReady : values (loadPoint s) 10 = coefficient.raw.val := by
    unfold values argumentAddress
    rw [if_pos (by decide)]
    have addr : (loadPoint s).reg 26 = (tableAt base).base + 272#64 := prepared.work.curve
    rw [addr]
    exact prepared.work.coefficientWord
  have pc : (loadPoint s).pc = base + 118#64 := by
    rw [prepared.inCopy.pc, start.pc, c.pc]
    change base + 46#64 + 72#64 = base + 118#64
    bv_omega
  obtain ⟨t, arithmetic, atEnd, future, result⟩ :=
    execute_arithmetic (loadPoint s) p pc (workspace_resources c prepared.work) x y z coefficientReady
  have geometry := output_geometry c prepared.work arithmetic
  obtain ⟨write, restore⟩ := output_grants c prepared.work arithmetic
  obtain ⟨outEvents, finalEvents, writes, returns⟩ :=
    store_path atEnd future write restore geometry.validSource geometry.validDest geometry.apart
  have stored := store_point_effect t geometry.validSource geometry.validDest geometry.apart
  have saved := slots_restored arithmetic prepared.saveValid prepared.inCopy stored prepared.inputValid
    geometry.validDest prepared.inputSeparate geometry.savedSeparate geometry.savedSlots geometry.savedScratch
  have exit := close_frame_effect (storePoint t)
  have outputValue := (stored_coordinates t stored).trans result
  have out : t.reg 9#5 = s.reg 10#5 := (call_registers arithmetic).2.trans prepared.work.point
  have stack : (storePoint t).reg 2#5 = s.reg 2#5 - 432#64 :=
    (stored.registers 2 (by decide)).trans (arithmetic_stack prepared.work arithmetic)
  refine ⟨t, arithmetic, atEnd, ?_, ⟨?_, ?_, saved.2.trans link, saved.1⟩⟩
  · unfold invocationTrace
    rw [← opens.observations_eq, ← loads.observations_eq, ← writes.observations_eq, ← returns.observations_eq]
    simp only [List.append_assoc]
    exact (parent_linked opens).append ((parent_linked loads).append
      ((arithmetic_replay_trace arithmetic).append ((parent_linked writes).append (parent_linked returns))))
  · rw [out] at outputValue
    simpa only [pointAt, exit.2.2, residues] using outputValue
  · rw [exit.1, stack]
    bv_omega

end Crypto.P256.PointDouble.RISCV64
