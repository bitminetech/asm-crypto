import Proofs.Ed25519PublicKey.RISCV64SHALengthStoresAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

structure SHALengthLoopMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 310 s
  pc : s.pc = base + 140#64
  even : s.pc.toNat % 2 = 0
  hi : s.reg 6#5 = 0#64
  lo : s.reg 5#5 = 256#64
  index : s.reg 7#5 = 7#64
  slots : RAMWindow (s.reg 28#5) 16
  readable : ∀ j < 16, s.mem.canRead (s.reg 28#5 + BitVec.ofNat 64 j) 1 = true
  writable : ∀ j < 16, s.mem.canWrite (s.reg 28#5 + BitVec.ofNat 64 j) 1 = true

private theorem lengthBranch_keepsMemory (s : CPU) :
    ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative 7#5 (-20#64)).step s).mem = s.mem := by
  change (if 0 ≤ (s.reg 7#5).toInt then {s with pc := s.pc + (-20#64)} else s.advance 4).mem = s.mem
  split <;> rfl

private theorem lengthStore_keepsWrite (s : CPU) (p : Addr) :
    (lengthRun lengthStore s).mem.canWrite p 1 = s.mem.canWrite p 1 := by
  rw [lengthStore_shape, lengthBranch_keepsMemory]
  exact (execute_grants lengthWriteCore s p 1).1

theorem lengthLoop_keepsWrite (s : CPU) (n : Nat) (p : Addr) :
    (runLengthStores s n).mem.canWrite p 1 = s.mem.canWrite p 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (lengthStore_keepsWrite (runLengthStores s n) p).trans ih

theorem lengthLoop_keepsRead (s : CPU) (n : Nat) (p : Addr) :
    s.mem.canRead p 1 = true → (runLengthStores s n).mem.canRead p 1 = true := by
  induction n with
  | zero => exact id
  | succ n ih =>
    rw [runLengthStores, lengthStore_shape, lengthBranch_keepsMemory]
    exact fun h => (execute_grants lengthWriteCore (runLengthStores s n) p 1).2 (ih h)

private theorem transportText {image : List (Array UInt8)} {base : Addr} {extent : Nat} {s out : CPU}
    (text : CallerText image base extent s) (memory : out.mem = s.mem) :
    CallerText image base extent out := by
  refine ⟨?_, text.ram, ?_, text.length⟩
  · intro j fit
    change UInt8.ofBitVec (out.mem.read8 (base + BitVec.ofNat 64 j)) = _
    rw [memory]
    exact text.loaded j fit
  · rw [memory]
    exact text.exec

set_option maxRecDepth 8192 in
private theorem store_fromLoop {base : Addr} {s : CPU} (entry : SHALengthLoopMemory base s)
    (n : Nat) (fit : n < 8) (text : CallerText image base 310 (runLengthStores s n)) :
    LengthStorePlacement (runLengthStores s n) := by
  let current := runLengthStores s n
  have result := runLengthStores_effect s entry.hi entry.lo entry.index n (by omega)
  have same : current.pc = s.pc := by rw [show current.pc = _ from result.pc, if_pos fit, BitVec.add_zero]
  have hi : current.reg 28#5 = s.reg 28#5 + BitVec.ofNat 64 n := result.pointer
  have lo : current.reg 28#5 + 8#64 = s.reg 28#5 + BitVec.ofNat 64 (n + 8) := by
    rw [hi, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  exact seedLengthStore_fromMemory
    ⟨text, same.trans entry.pc, (congrArg (fun p : Addr => p.toNat % 2) same).trans entry.even,
      hi.symm ▸ entry.slots.offset (k := n) (size := 1) (by omega) (by decide),
      lo.symm ▸ entry.slots.offset (k := n + 8) (size := 1) (by omega) (by decide),
      by rw [hi, lengthLoop_keepsWrite]; exact entry.writable n (by omega),
      by rw [lo, lengthLoop_keepsWrite]; exact entry.writable (n + 8) (by omega)⟩

set_option maxRecDepth 8192 in
theorem seedLengthLoop_keepsText {base : Addr} {s : CPU} (entry : SHALengthLoopMemory base s)
    (n : Nat) (fit : n ≤ 8) : CallerText image base 310 (runLengthStores s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have text := ih (by omega)
    have placement := store_fromLoop entry n (by omega) text
    have wrote := text.segment placement.wrote (by decide +kernel) rfl
    have next : (runLengthStores s (n + 1)).mem = (lengthBranchReady (runLengthStores s n)).mem := by
      rw [runLengthStores, lengthStore_shape, lengthBranch_keepsMemory]
    exact transportText wrote next

theorem seedLengthLoop_fromMemory {base : Addr} {s : CPU} (entry : SHALengthLoopMemory base s) :
    ∀ i : Fin 8, LengthStorePlacement (runLengthStores s i.val) :=
  fun i => store_fromLoop entry i.val i.isLt (seedLengthLoop_keepsText entry i.val (by have := i.isLt; omega))

end Crypto.Ed25519.PublicKey.RISCV64
