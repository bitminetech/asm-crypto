import Proofs.SHA512OneShot.ARM64FinalizeControl
import Proofs.SHA512OneShot.ARM64ZeroPad

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta read8_of_cell read8_write8 cells_write8_outside)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (tailCount)
open Crypto.SHA512Block.ARM64 (seedMarkerCode seedZeroPrefix zeroTestCode zeroTest_effect)

def mark (s : Arm64.State) := runDecoded seedMarkerCode s
def padBlock (s : Arm64.State) (n : Nat) :=
  runDecoded zeroTestCode (seedZeroPrefix (mark s) (127 - n))

structure PadInput (s : Arm64.State) (count : Word) : Prop where
  marker : MarkerGrants s count
  clear : ∀ i, count.toNat % 128 < i → i < 128 →
    s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true

structure PadResult (s out : Arm64.State) (count : Word) : Prop where
  pc : out.pc = s.pc + 40#64
  storedCount : out.readReg64 .x9 = count
  context : out.readReg64 .x19 = s.readReg64 .x19
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  output : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  status : out.status = s.status
  message : ∀ j < count.toNat % 128, out.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 j) =
    s.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 j)
  marker : out.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 (count.toNat % 128)) = 128#8
  zeros : ∀ j, count.toNat % 128 < j → j < 128 →
    out.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 j) = 0#8
  canRead : ∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true
  canWrite : ∀ p n, out.mem.canWrite p n = s.mem.canWrite p n
  outside : ∀ p, 128 ≤ (p - s.readReg64 .x21).toNat → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
theorem padBlock_result (s : Arm64.State) (count : Word) (ready : PadInput s count) :
    PadResult s (padBlock s (count.toNat % 128)) count := by
  let n := count.toNat % 128
  let m := mark s
  let zeroed := seedZeroPrefix m (127 - n)
  let out := padBlock s n
  have fit : n < 128 := Nat.mod_lt _ (by decide)
  have occupied : n + 1 + (127 - n) = 128 := by omega
  have mr := marker_effect s count ready.marker
  have low : count &&& 127#64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [tailCount, BitVec.toNat_ofNat]
    change n = n % 2^64
    exact (Nat.mod_eq_of_lt (by omega : n < 2^64)).symm
  have index : m.readReg64 .x10 = BitVec.ofNat 64 (n+1) := by
    rw [show m.readReg64 .x10 = _ from mr.cursor, low, BitVec.ofNat_add]
  have memory : m.mem = s.mem.write8 (s.readReg64 .x21 + BitVec.ofNat 64 n) 128 := by
    rw [show m.mem = _ from mr.memory, low]
  have write (i : Nat) (after : n + 1 ≤ i) (bound : i < 128) :
      m.mem.canWrite (m.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true := by
    rw [memory, show m.readReg64 .x21 = _ from mr.buffer, Crypto.ARM64.Imported.canWrite_write8]
    exact ready.clear i (by omega) bound
  have clear := zeroPrefix_effect m (n+1) (127-n) index write (by rw [occupied])
  have last : zeroed.readReg64 .x10 = BitVec.ofNat 64 128 := by
    rw [show zeroed.readReg64 .x10 = _ from clear.cursor, occupied]
  have tested := zeroTest_effect zeroed ⟨128, by decide⟩ last
  have reg (r : Arm64.Reg) : out.readReg64 r = zeroed.readReg64 r := by
    change (runDecoded zeroTestCode zeroed).readReg64 r = zeroed.readReg64 r
    unfold Arm64.State.readReg64
    cases r <;> simp [tested.stack, tested.regs]
  have still : out.mem = zeroed.mem := tested.mem
  have noClear (j : Nat) (inside : j ≤ n) :
      out.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 j) = m.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 j) := by
    rw [still]
    apply read8_of_cell
    apply clear.outside
    rw [show m.readReg64 .x21 = _ from mr.buffer, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Or.inl (by omega)
  refine ⟨?_, (reg .x9).trans (clear.count.trans mr.count), (reg .x19).trans (clear.context.trans mr.context),
    (reg .x21).trans (clear.buffer.trans mr.buffer), (reg .x20).trans (clear.target.trans mr.output),
    tested.stack.trans (clear.stack.trans mr.stack), tested.status.trans (clear.status.trans mr.status), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show out.pc = _ from tested.pc, if_pos rfl, show zeroed.pc = _ from clear.pc,
      show m.pc = _ from mr.pc, BitVec.add_assoc]
    rfl
  · intro j inside
    rw [noClear j (by omega), memory, read8_write8, if_neg]
    intro same
    have eq := congrArg (fun a : Word => (a - s.readReg64 .x21).toNat) same
    change (s.readReg64 .x21 + BitVec.ofNat 64 j - s.readReg64 .x21).toNat =
      (s.readReg64 .x21 + BitVec.ofNat 64 n - s.readReg64 .x21).toNat at eq
    rw [address_delta, address_delta, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega : n < 2^64)] at eq
    omega
  · rw [noClear n (by omega), memory, read8_write8, if_pos rfl]
    rfl
  · intro j low high
    rw [still, ← show m.readReg64 .x21 = _ from mr.buffer]
    exact clear.zeroed j (by omega) (by omega)
  · intro p width readable
    rw [still]
    apply clear.canRead
    rw [memory]
    exact Crypto.ARM64.Imported.canRead_write8 _ _ _ _ _ readable
  · intro p width
    rw [still, clear.canWrite, memory, Crypto.ARM64.Imported.canWrite_write8]
  · intro p away
    have kept := clear.outside p (by rw [show m.readReg64 .x21 = _ from mr.buffer, occupied]; exact Or.inr away)
    rw [still, kept, memory]
    apply cells_write8_outside
    intro inside
    rw [inside, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)] at away
    omega

end Crypto.SHA512OneShot.ARM64
