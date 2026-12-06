import Proofs.Ed25519PublicKey.RISCV64PointCalls
import Proofs.SHA512Block.RISCV64GroupFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk execute_append)
open Crypto.SHA512Block.RISCV64 (scalar)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)

def snapshotPair (source : Reg) (targetOffset i : Nat) : List Op :=
  [scalar (.load .double 5 source (BitVec.ofNat 64 (8 * i))) 4,
   scalar (.store .double 5 2 (BitVec.ofNat 64 (targetOffset + 8 * i))) 2]

def snapshotCode (source : Reg) (targetOffset : Nat) : Nat → List Op
  | 0 => []
  | n + 1 => snapshotCode source targetOffset n ++ snapshotPair source targetOffset n

def pointAddFirstImage := (Ed25519PublicKeyImage.RISCV64.point_add.drop 15).take 32
def pointAddSecondImage := (Ed25519PublicKeyImage.RISCV64.point_add.drop 47).take 32
def pointDoubleImage := (Ed25519PublicKeyImage.RISCV64.point_double.drop 15).take 32

set_option maxRecDepth 8192 in
theorem pointSnapshot_decodes :
    pointAddFirstImage.mapM decodeChunk = some (snapshotCode 11#5 0 16) ∧
      pointAddSecondImage.mapM decodeChunk = some (snapshotCode 12#5 128 16) ∧
      pointDoubleImage.mapM decodeChunk = some (snapshotCode 11#5 0 16) := by decide +kernel

def snapshotBase (s : CPU) (offset : Nat) := s.reg 2#5 + BitVec.ofNat 64 offset
def snapshotWord (s : CPU) (source : Reg) (i : Nat) :=
  s.mem.read64 (s.reg source + BitVec.ofNat 64 (8 * i))

private theorem snapshotPair_effect (s : CPU) (source : Reg) (off i : Nat) :
    let out := execute (snapshotPair source off i) s
    out.mem = s.mem.write64 (snapshotBase s off + BitVec.ofNat 64 (8 * i)) (snapshotWord s source i) ∧
      out.pc = s.pc + 6#64 ∧ (∀ r, r ≠ 5#5 → out.reg r = s.reg r) := by
  let fetched := (s.advance 4).put 5#5 (snapshotWord s source i)
  have load_step : (scalar (.load .double 5 source (BitVec.ofNat 64 (8 * i))) 4).step s = fetched := rfl
  have store_step : (scalar (.store .double 5 2 (BitVec.ofNat 64 (off + 8 * i))) 2).step fetched =
      (fetched.advance 2).write (s.mem.write64 (snapshotBase s off + BitVec.ofNat 64 (8 * i))
        (snapshotWord s source i)) := by
    change (fetched.advance 2).write
      (fetched.mem.write64 (fetched.reg 2#5 + BitVec.ofNat 64 (off + 8 * i)) (fetched.reg 5#5)) = _
    simp (config := {decide := true}) [fetched, snapshotBase, BitVec.ofNat_add, BitVec.add_assoc]
  dsimp only
  simp only [snapshotPair, execute, List.foldl_cons, List.foldl_nil, load_step, store_step]
  refine ⟨rfl, ?_, ?_⟩
  · simp [fetched, BitVec.add_assoc]
  · intro r tmp
    rw [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, if_neg tmp,
      Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl

def SnapshotDisjoint (s : CPU) (source : Reg) (off : Nat) : Prop :=
  ∀ i : Fin 16, ∀ j : Fin 8, 128 ≤
    (s.reg source + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - snapshotBase s off).toNat

structure PointSnapshot (s out : CPU) (source : Reg) (off n : Nat) : Prop where
  pc : out.pc = s.pc + BitVec.ofNat 64 (6 * n)
  memory : out.mem = writeWords s.mem (snapshotBase s off) (snapshotWord s source) n
  preserved : ∀ r, r ≠ 5#5 → out.reg r = s.reg r

set_option maxRecDepth 8192 in
theorem snapshot_effect_bounded (s : CPU) (source : Reg) (temp : source ≠ 5#5) (off n : Nat)
    (disjoint : ∀ i : Fin n, ∀ j : Fin 8, 8 * n ≤
      (s.reg source + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - snapshotBase s off).toNat) :
    PointSnapshot s (execute (snapshotCode source off n) s) source off n := by
  induction n with
  | zero => refine ⟨?_, rfl, fun _ _ => rfl⟩; simp [snapshotCode, execute]
  | succ n ih =>
    let mid := execute (snapshotCode source off n) s
    have prior := ih (fun i j => (show 8 * n ≤ 8 * (n + 1) by omega).trans (disjoint i.castSucc j))
    have part := snapshotPair_effect mid source off n
    change PointSnapshot s (execute (snapshotCode source off n ++ snapshotPair source off n) s)
      source off (n + 1)
    rw [execute_append]
    have base : snapshotBase mid off = snapshotBase s off := by
      rw [snapshotBase, snapshotBase, show mid.reg 2#5 = _ from prior.preserved 2#5 (by decide)]
    have word : snapshotWord mid source n = snapshotWord s source n := by
      rw [snapshotWord, snapshotWord, show mid.reg source = _ from prior.preserved source temp,
        show mid.mem = _ from prior.memory]
      apply read64_eq_of_cells
      intro j
      apply writeWords_outside
      exact (show 8 * n ≤ 8 * (n + 1) by omega).trans (disjoint ⟨n, by omega⟩ j)
    refine ⟨?_, ?_, fun r h => (part.2.2 r h).trans (prior.preserved r h)⟩
    · rw [part.2.1, show mid.pc = _ from prior.pc, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    · rw [part.1, word, base, show mid.mem = _ from prior.memory]
      rfl

theorem snapshot_effect (s : CPU) (source : Reg) (temp : source ≠ 5#5) (off n : Nat)
    (bound : n ≤ 16) (disjoint : SnapshotDisjoint s source off) :
    PointSnapshot s (execute (snapshotCode source off n) s) source off n :=
  snapshot_effect_bounded s source temp off n
    (fun i j => (show 8 * n ≤ 128 by omega).trans (disjoint (i.castLE bound) j))

theorem snapshot_words (s : CPU) (source : Reg) (temp : source ≠ 5#5) (off : Nat)
    (disjoint : SnapshotDisjoint s source off) (i : Fin 16) :
    (execute (snapshotCode source off 16) s).mem.read64
      (snapshotBase s off + BitVec.ofNat 64 (8 * i.val)) = snapshotWord s source i.val := by
  rw [(snapshot_effect s source temp off 16 (by decide) disjoint).memory]
  exact writeWords_word _ _ _ 16 i.val i.isLt (by decide)

end Crypto.Ed25519.PublicKey.RISCV64
