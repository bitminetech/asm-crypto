import Proofs.KzgFrPow.RISCVRounds

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Kzg.FrInverse (encodeValue appendBit bitsFromHigh)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def scanOutput (e : ExponentWords) (s : CPU) := scanned e 256 s
def bodyOutput (e : ExponentWords) (s : CPU) := runRoundsFor e (rounds e.value 256) (scanOutput e s)
def bodyEvents (e : ExponentWords) (s : CPU) : List (List Access) :=
  scanEvents e 256 s ++ loopEventsFor e (rounds e.value 256) (scanOutput e s)

structure BodyResult (base : Addr) (e : ExponentWords) (s t : CPU) (a : Fr) : Prop where
  trace : LinkedReplay base s (bodyEvents e s) t
  resources : RoundResources base t e
  frame : RoundFrame s t
  pc : t.pc = base + 0xce#64
  stack : t.reg 2#5 = s.reg 2#5
  destination : t.reg 9#5 = s.reg 9#5
  value : (readLimbs t.mem (accumulator t)).value = encodeValue (Fr.powNat a e.value)

set_option maxRecDepth 12000 in
theorem RoundResources.body {base : Addr} {e : ExponentWords} {s : CPU}
    (resources : RoundResources base s e) (pc : s.pc = base + 0x60#64)
    (count : s.reg 19#5 = 255#64) (fits : e.value < 2^256) (a : Fr)
    (source : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (one : (readLimbs s.mem (accumulator s)).value = encodeValue Fr.one) :
    BodyResult base e s (bodyOutput e s) a := by
  let v := scanOutput e s
  have found := scan_for resources.scan pc 255 (by decide) count
  have after : RoundResources base v e :=
    resources.after_control found.frame.memory found.frame.stack found.frame.exp
  have input : (readLimbs v.mem (copyAddress v)).value = encodeValue a := by
    rw [show v.mem = s.mem from found.frame.memory,
      show copyAddress v = copyAddress s from congrArg (· + 32#64) found.frame.stack]
    exact source
  have init : (readLimbs v.mem (accumulator v)).value = encodeValue (Fr.powNat a 0) := by
    rw [show v.mem = s.mem from found.frame.memory, show accumulator v = accumulator s from found.frame.stack,
      Fr.powNat_zero]
    exact one
  have scannedFrame : RoundFrame s v := by
    intro p _
    exact congrArg (fun m : Arm64.Memory => m.cells p) found.frame.memory
  have goalPower := scanned_bits e.value fits
  cases number : rounds e.value 256 with
  | zero =>
    have position : v.pc = base + 0xce#64 := by
      have path : v.pc = base + (if rounds e.value 256 = 0 then 0xce#64 else 0x80#64) := found.pc
      simpa only [number, if_pos rfl] using path
    have total : e.value = 0 := by simpa only [number, bitsFromHigh, List.foldl_nil] using goalPower.symm
    have body_eq : bodyOutput e s = v := by simp only [bodyOutput, number, runRoundsFor]; rfl
    rw [body_eq]
    exact ⟨by simpa only [bodyEvents, number, loopEventsFor, List.append_nil] using found.trace,
      after, scannedFrame, position, found.frame.stack, found.frame.output, by simpa only [total] using init⟩
  | succ n =>
    have nFits : n < 256 := by
      have bound := rounds_le e.value 256
      omega
    have start : v.pc = base + 0x80#64 := by
      have path : v.pc = base + (if rounds e.value 256 = 0 then 0xce#64 else 0x80#64) := found.pc
      simpa only [number, Nat.succ_ne_zero, if_false] using path
    have i : v.reg 19#5 = BitVec.ofNat 64 n := by
      have seen := found.count (by rw [number]; omega)
      simpa only [number, Nat.succ_sub_one] using seen
    have ran := after.loop n nFits start i a 0 input init
    have body_eq : bodyOutput e s = runRoundsFor e (n + 1) v := by
      simp only [bodyOutput, number]; rfl
    have value := ran.exponent
    have fold : (bitsFromHigh e.value (n + 1)).foldl appendBit 0 = e.value := by
      rwa [number] at goalPower
    rw [fold] at value
    rw [body_eq]
    exact ⟨by simpa only [bodyEvents, number] using found.trace.append ran.trace, ran.resources,
      scannedFrame.trans ran.frame found.frame.stack, ran.pc, ran.stack.trans found.frame.stack,
      ran.destination.trans found.frame.output, value⟩

end Crypto.Kzg.FrPow.RISCV64
