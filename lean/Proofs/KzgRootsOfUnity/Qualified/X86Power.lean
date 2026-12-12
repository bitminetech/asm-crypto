import Proofs.KzgRootsOfUnity.Qualified.X86PowerEnter
import Proofs.KzgRootsOfUnity.ExponentValue
import Proofs.KzgFrPow.X86Finish

import Proofs.KzgFrPow.X86TraceBound

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.Kzg.FrInverse (encodeValue decode_encodeValue)
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice)

theorem point_exponent {entry s : Cpu} {base : Val} {order : Nat}
    (args : PowerArgs entry s base)
    (words : ∀ i : Fin 4, s.mem.readSize .q (locals entry + BitVec.ofNat 64 (8 * i.val)) =
      (ExponentWords.ofNat (exponent order)).word i.val) :
    (Crypto.Kzg.FrPow.X86_64.exponentAt s).value = exponent order := by
  apply exponent_value_eq
  · exact (readLimbs s.mem (Crypto.Kzg.FrPow.X86_64.exponentInput s).base).value_lt
  · intro i within
    have word := Crypto.Kzg.FrPow.X86_64.exponent_at_word s ⟨i, within⟩
    change s.mem.readSize .q (s.regs.get .rsi + BitVec.ofNat 64 (8 * i)) = _ at word
    rw [args.expPtr] at word
    exact word.symm.trans (words ⟨i, within⟩)

private theorem point_answer {entry s : Cpu} {base : Val} {order : Nat}
    (args : PowerArgs entry s base)
    (words : ∀ i : Fin 4, s.mem.readSize .q (locals entry + BitVec.ofNat 64 (8 * i.val)) =
      (ExponentWords.ofNat (exponent order)).word i.val) :
    Crypto.Kzg.FrPow.X86_64.answer s = encodeValue (root order) := by
  rw [Crypto.Kzg.FrPow.X86_64.answer, point_exponent args words, Crypto.Kzg.FrPow.X86_64.originalFr]
  change encodeValue (EthLib.Cryptography.Bls.Fr.powNat
    (Crypto.Kzg.FrInverse.decodeValue (readLimbs s.mem (s.regs.get .rdi)).value) (exponent order)) = _
  rw [args.input, args.value, decode_encodeValue]
  rfl

private theorem widen_pow {base : Val} {a : Authority} {scope : BorrowScope} {s t : Cpu}
    {events : List Event}
    (path : LinkedReplay base (Crypto.Kzg.FrPow.X86_64.restrictAuthority scope a) s events t) :
    LinkedReplay base a s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form granted rest ih =>
    exact .step live fetched form (Crypto.Kzg.FrPow.X86_64.widen_grant granted) ih

structure Powered (base : Val) (authority : Authority) (entry before out : Cpu) (order : Nat) : Prop where
  trace : ∃ events : List Event, events.length ≤ Crypto.Kzg.FrPow.X86_64.stepBound ∧ LinkedReplay base authority before events out
  canonicalTrace : LinkedReplay base authority before (Crypto.Kzg.FrPow.X86_64.serialEvents before) out
  pc : out.rip = base + 0x76#64
  sp : out.regs.get .rsp = locals entry
  table : out.regs.get .rbx = entry.regs.get .rsi
  orderReg : out.regs.get .rbp = BitVec.ofNat 64 order
  live : out.ms = none
  value : (readLimbs out.mem (locals entry + 32#64)).value = encodeValue (root order)
  frame : ∀ p, ¬(regionSlice (stackArea entry) 0 200).Contains p →
    ¬(regionSlice (stackArea entry) 240 32).Contains p → out.mem.read p = before.mem.read p

theorem run_power {base : Val} {entry s : Cpu} {order : Nat}
    (c : ScopedInvocation base entry order) {events : List Event}
    (path : LinkedReplay base c.authority entry events s) (args : PowerArgs entry s base)
    (link : s.mem.readSize .q (s.regs.get .rsp) = base + 0x76#64)
    (table : s.regs.get .rbx = entry.regs.get .rsi) (size : s.regs.get .rbp = BitVec.ofNat 64 order)
    (words : ∀ i : Fin 4, s.mem.readSize .q (locals entry + BitVec.ofNat 64 (8 * i.val)) =
      (ExponentWords.ofNat (exponent order)).word i.val) :
    ∃ out, Powered base c.authority entry s out order := by
  obtain ⟨child, rfl, authority⟩ := power_invocation c path args
  have native := widen_pow (of_power child.serial_trace)
  rw [authority] at native
  have actual := child.finish_result
  have sp : (Crypto.Kzg.FrPow.X86_64.serial child.cpu).regs.get .rsp = locals entry := by
    rw [actual.stack, args.stack, childStack, BitVec.sub_add_cancel]
  have point := actual.value
  change (readLimbs _ (child.cpu.regs.get .rdx)).value = _ at point
  rw [args.output, point_answer args words] at point
  have rb := (actual.saved (0 : Fin 6)).trans table
  have bp := (actual.saved (1 : Fin 6)).trans size
  refine ⟨_, ⟨⟨_, Crypto.Kzg.FrPow.X86_64.serial_bound child.cpu, native⟩, native, actual.pc.trans link, sp, rb, bp, actual.live, point, ?_⟩⟩
  intro p offStack offPoint
  have x : ¬(Crypto.Kzg.FrPow.X86_64.totalStack child.cpu).Contains p := by rwa [power_stack_slice args.stack]
  have pointPlace : Crypto.Kzg.FrPow.X86_64.outputArea child.cpu = regionSlice (stackArea entry) 240 32 := by
    change (⟨child.cpu.regs.get .rdx, 32⟩ : Region) = _
    rw [args.output]
    exact point_slice entry
  have y : ¬(Crypto.Kzg.FrPow.X86_64.outputArea child.cpu).Contains p := by rwa [pointPlace]
  exact Crypto.ARM64.Imported.read8_of_cell p (actual.frame p x y)

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
