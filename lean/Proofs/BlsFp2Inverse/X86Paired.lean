import Proofs.BlsFp2Inverse.X86Serial

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Inverse.ARM64 (valueAt)
open Crypto.BlsFpNeg (modulus ofLE_words)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations observations_length)
open EthLib.Base.ByteOrder (ofLE)

theorem initial_bounds {base : Val} (c : Invocation fast base) :
    let saved := execute enter c.cpu
    valueAt (layout c.cpu) (Crypto.X86_64.byteView saved.mem) (.input 0) < modulus ∧
    valueAt (layout c.cpu) (Crypto.X86_64.byteView saved.mem) (.input 48) < modulus := by
  have start := initial_values c
  dsimp only
  rw [start.1, start.2]
  unfold inputValue
  simp only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words]
  exact c.canonical

theorem paired {base : Val} (c d : Invocation fast base) (same : Public c.cpu d.cpu) :
    ∃ outS outT trace, trace.length ≤ instructionBound fast ∧
      LinkedReplay (family fast base) c.authority c.cpu trace outS ∧
      LinkedReplay (family fast base) d.authority d.cpu trace outT ∧
      SerialResult c outS ∧ SerialResult d outT := by
  have a := start_replay c
  have b := start_replay d
  have readyS := start_ready c a
  have readyT := start_ready d b
  have canonicalS := initial_bounds c
  have canonicalT := initial_bounds d
  obtain ⟨s, t, mid, length, bodyS, bodyT, resultS, resultT⟩ := body_pair same readyS readyT
    (start_return_words c) (start_return_words d) canonicalS.1 canonicalS.2 canonicalT.1 canonicalT.2
  have endS := end_replay resultS
  have endT := end_replay resultT
  have startTrace := enter_public (c.pc.trans d.pc.symm) same.stack c.live d.live
  have endTrace := leave_public (resultS.pc.trans resultT.pc.symm)
    (resultS.pointers.work.trans ((congrArg Layout.temporary same.layout).trans resultT.pointers.work.symm))
    resultS.live resultT.live
  rw [← startTrace] at b
  rw [← endTrace] at endT
  have wholeS := a.append (bodyS.append endS)
  have wholeT := b.append (bodyT.append endT)
  exact ⟨_, _, _, by simp only [List.length_append, observations_length, instructionBound]; omega,
    wholeS, wholeT, serial_result c resultS wholeS, serial_result d resultT wholeT⟩

end Crypto.BlsFp2Inverse.X86_64
