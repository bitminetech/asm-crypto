import Proofs.BlsSkToPk.RISCVEntry

namespace Crypto.BlsSkToPk.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants LeafGrants LeafImage)
open Crypto.BlsSecretKey.RISCV64 (entryImage instructions modulusOffset modulusAddress validModulus)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

set_option maxRecDepth 17000
set_option maxHeartbeats 3200000

def table (s : CPU) : Region := ⟨secretBase s.pc + BitVec.ofInt 64 modulusOffset,32⟩

structure ParserResources (s : CPU) : Prop where
  code : Loaded (imagesAt s) s.mem
  exec : CodeGrants instructions (secretBase s.pc) s
  valid : (input s).Valid
  tableValid : (table s).Valid
  space : (layoutAt s).Good
  aligned : (s.reg 2#5).toNat % 16 = 0
  tableAligned : (table s).base.toNat % 8 = 0
  inputAway : (input s).Disjoint (layoutAt s).area
  tableAway : (table s).Disjoint (layoutAt s).area
  readable : ∀ p, (input s).Contains p → s.mem.canRead p 1 = true
  constants : ∀ p, (table s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (layoutAt s).area.Contains p → s.mem.canWrite p 1 = true
  literal : readLimbs s.mem (table s).base = modulusWords

variable {s t : CPU}

theorem Launched.ptr (h : Launched s.pc s t) : modulusAddress t = (table s).base := by
  rw [modulusAddress,h.pc]; rfl

theorem Launched.literal (r : ParserResources s) (h : Launched s.pc s t) : validModulus t := by
  have same (p : Addr) (hit : (table s).Contains p) : t.mem.cells p = s.mem.cells p :=
    h.outside r.space p (fun stack => r.tableAway p ⟨hit,stack⟩)
  have eq := Crypto.P256.PointLoad.read_limbs_on r.tableValid same 0 (by change 0 + 32 ≤ 32; decide)
  simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] at eq
  have reg : (t.put 29#5 (modulusAddress t)).reg 29#5 = (table s).base := by
    simp (config := {decide := true}) [CPU.reg,CPU.put,h.ptr]
  unfold validModulus Crypto.Kzg.FrFromBytes.RISCV64.modulusWordsAt
  simp only [show (t.put 29#5 (modulusAddress t)).reg 29 = _ from reg]
  exact eq.trans r.literal

theorem Launched.grants (h : Launched s.pc s t) (r : ParserResources s)
    (path : Replay (imagesAt s) s (launchTrace s) t) :
    CodeGrants instructions (secretBase s.pc) t ∧ LeafGrants entryImage (secretBase s.pc) t ∧
    t.mem.canRead (modulusAddress t) 32 = true := by
  have rights : CodeGrants instructions (secretBase s.pc) t := by
    refine ⟨r.exec.align,?_⟩
    simpa only [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.keeps_permissions]
      using r.exec.executable
  have fit : 2048+32 ≤ (layoutAt s).bytes := by change 2048+32 ≤ 2480; decide
  have v : (layoutAt s).scalar.Valid := r.space.extent _ _ fit
  refine ⟨rights,⟨rights.align,rights.executable,?_,Nat.mod_one _,?_,?_⟩,?_⟩
  · change t.mem.canRead (t.reg 10#5) 32 = true
    rw [h.input]
    rw [h.memory,(save_effect s).memory]
    apply Crypto.HMACSHA256.ARM64.writeWords_canRead
    simpa only [RISCV64.input,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
      caller_region_read _ _ r.valid r.readable 0 32 (Nat.le_refl 32)
  · change (t.reg 11#5).toNat % 8 = 0
    rw [h.scalar]
    change (s.reg 2#5 - 432#64).toNat % 8 = 0
    have bound : 2480 ≤ (s.reg 2#5).toNat := r.space.room
    have align := r.aligned
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    change ((s.reg 2#5).toNat - 432) % 8 = 0
    omega
  · change t.mem.canWrite (t.reg 11#5) 32 = true
    rw [h.scalar]
    simpa only [Stack.scalar_eq,BitVec.ofNat_eq_ofNat,BitVec.add_zero,Arm64.Memory.canWrite,
      Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.keeps_permissions] using
      caller_region_write _ _ v (fun p hit => r.stackWrite p (r.space.inside _ _ fit p hit)) 0 32 (Nat.le_refl 32)
  · rw [h.ptr,h.memory,(save_effect s).memory]
    apply Crypto.HMACSHA256.ARM64.writeWords_canRead
    simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
      caller_region_read _ _ r.tableValid r.constants 0 32 (Nat.le_refl 32)

end Crypto.BlsSkToPk.RISCV64
