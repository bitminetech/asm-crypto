import Proofs.Secp256k1ModPow.X86Exit

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X25519.Invert.X86_64 (copy_prefix)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

structure CopySeparation (s : Cpu) : Prop where
  base : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (s.regs.get .rdi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val - s.regs.get .rsp).toNat
  oneFromBase : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (s.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val - s.regs.get .rsp).toNat
  oneFromAcc : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (s.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val - (s.regs.get .rsp + 32#64)).toNat

def baseMemory (s : Cpu) : Mem := writes s.mem (s.regs.get .rsp)
  (fun i => s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i))) 4

def initializedMemory (s : Cpu) : Mem := writes (baseMemory s) (s.regs.get .rsp + 32#64)
  (fun i => s.mem.readSize .q (s.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i))) 4

private theorem writes_congr (m : Mem) (p : Val) (a b : Nat → Val) (n : Nat)
    (same : ∀ i < n, a i = b i) : writes m p a n = writes m p b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [writes, writes, ih (fun i hi => same i (by omega)), same n (by omega)]

def copiedInputs (s : Cpu) : Cpu := execute (copyBase ++ copyOne) s

structure CopiedInputs (s t : Cpu) : Prop where
  memory : t.mem = initializedMemory s
  live : t.ms = none
  kept : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem copied_effect (s : Cpu) (live : s.ms = none) (apart : CopySeparation s) :
    CopiedInputs s (copiedInputs s) := by
  let first := execute copyBase s
  have b := copy_prefix s .rdi .rsp 0 0 (fun i => if i = 0 then 3 else 4)
    (fun i => if i = 0 then 4 else 5) 4 live (by decide) (by decide)
    (by simpa only [Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using apart.base)
  have bMem : first.mem = baseMemory s := by
    simpa only [copyBase, baseMemory, Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using b.memory
  have bReg (r : GPR) (away : r ≠ .rax) : first.regs.get r = s.regs.get r := b.regs r away
  have bLive : first.ms = none := b.live
  have words (i : Nat) (bound : i < 4) :
      first.mem.readSize .q (first.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i)) =
        s.mem.readSize .q (s.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i)) := by
    rw [bReg .r12 (by decide), bMem, baseMemory, byteView_read64, writes_byteView, byteView_read64]
    apply read64_eq_of_cells
    intro j
    exact writeWords_outside _ _ _ _ _ (apart.oneFromBase i bound j)
  have separate (i : Nat) (bound : i < 4) (j : Fin 8) : 8 * 4 ≤
      ((first.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val) -
        (first.regs.get .rsp + BitVec.ofNat 64 32)).toNat := by
    rw [bReg .r12 (by decide), bReg .rsp (by decide)]
    exact apart.oneFromAcc i bound j
  have a := copy_prefix first .r12 .rsp 40 32 (fun _ => 5) (fun _ => 5) 4 bLive (by decide) (by decide) separate
  unfold copiedInputs
  rw [execute_append]
  refine ⟨?_, a.live, fun r away => (a.regs r away).trans (bReg r away)⟩
  unfold copyOne
  rw [a.memory, bMem, bReg .rsp (by decide), initializedMemory]
  have same (m : Mem) (p : Val) (word : Nat → Val) (n : Nat) :
      Crypto.X25519.Mul.Standard.X86_64.writes m p word n = writes m p word n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Crypto.X25519.Mul.Standard.X86_64.writes, writes, ih]
  rw [same]
  apply writes_congr
  intro i valid
  rw [← bMem]
  exact words i valid

end Crypto.Secp256k1.ModPow.X86_64
