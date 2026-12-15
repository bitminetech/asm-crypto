import Proofs.BlsKeyCacheFill.RISCVScanPath
import Proofs.Secp256k1PointMul.RISCVBoundaryGrants

namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.Poly1305.RISCV64 (savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Secp256k1.PointMul.RISCV64 (grants_liftPoly)

set_option maxRecDepth 16000
set_option maxHeartbeats 500000

theorem save_grants (s : CPU) (canWrite : ∀ j : Fin 13,
    (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val)) .double).permitted s.mem = true) :
    DataGrants saveCode s := by
  apply grants_liftPoly
  apply Crypto.Poly1305.RISCV64.data_grants_of_events
  rw [Crypto.Poly1305.RISCV64.caller_enter_data]
  intro access present
  obtain ⟨slot, inside, rfl⟩ := List.mem_map.mp present
  have bounds : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  have addr : Crypto.Poly1305.RISCV64.reservedStack s 144 + Crypto.Poly1305.RISCV64.savedOffset 144 slot =
      s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * slot.index) := by
    unfold Crypto.Poly1305.RISCV64.savedOffset
    rw [BitVec.ofNat_add]
    change s.reg 2#5 - 256#64 + (144#64 + BitVec.ofNat 64 (8 * slot.index)) = _
    bv_omega
  rw [addr]
  exact canWrite ⟨slot.index, bounds _ inside⟩

open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)

theorem pointer_grants (s : CPU) (first : canRead s (s.reg 11#5))
    (count : canRead s (s.reg 12#5)) (cap : canRead s (s.reg 13#5+24#64)) :
    DataGrants pointers s := by
  unfold canRead at first count cap
  simpa (config := {decide := true}) [pointers, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg] using And.intro first (And.intro count cap)

theorem capture_grants (s : CPU) (write : ∀ j : Fin 13,
    (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val)) .double).permitted s.mem = true)
    (first : canRead (saved s) (s.reg 11#5)) (count : canRead (saved s) (s.reg 12#5))
    (cap : canRead (saved s) (s.reg 13#5+24#64)) : DataGrants capture s := by
  rw [capture_bytes,grants_append,grants_append]
  have h := save_effect s
  refine ⟨⟨save_grants s write,pointer_grants (saved s) ?_ ?_ ?_⟩,⟨rfl,trivial⟩⟩
  · rw [h.output];exact first
  · rw [h.shared];exact count
  · rw [h.dest];exact cap

def captured (s : CPU) := execute capture s
def counted (s : CPU) := execute compareCount (captured s)
def carry (s : CPU) := (reserved s).reg 20#5 < (reserved s).reg 18#5
def within (s : CPU) := (reserved s).reg 20#5 ≤ (reserved s).reg 5#5
instance (s : CPU) : Decidable (carry s) := by unfold carry;infer_instance
instance (s : CPU) : Decidable (within s) := by unfold within;infer_instance

def beginTrace (s : CPU) :=
  observations capture s ++ if carry s then observations clipEnd (captured s) else
    observations compareCount (captured s) ++ if within s then [] else observations clipEnd (counted s)

theorem start_branches (s : CPU) : started s =
    if carry s then execute clipEnd (captured s)
    else if within s then counted s else execute clipEnd (counted s) := by
  have append (x y : List Op) (t : CPU) : execute (x++y) t = execute y (execute x t) := by
    simp only [execute,List.foldl_append]
  have cap : captured s = execute sumGate (reserved s) := by rw [captured,capture_bytes,append];rfl
  simp only [started,bounded,boundsCode,append,counted,cap,carry,within]
  split
  · rfl
  · split <;> simp [append,execute,List.foldl_append]

theorem gate_pc (s : CPU) :
    execute sumGate s = s.advance (if s.reg 20#5 < s.reg 18#5 then 8 else 4) := by
  by_cases h : s.regs[20].toNat < s.regs[18].toNat
  all_goals simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,BitVec.ult_eq_decide,BitVec.lt_def,BitVec.le_def,h,sumGate]

theorem compare_pc (s : CPU) :
    execute compareCount s = s.advance (if s.reg 20#5 ≤ s.reg 5#5 then 6 else 4) := by
  rw [bounds_bytes.1]
  have ge : s.regs[5].toNat < s.regs[20].toNat ↔ ¬s.regs[20].toNat ≤ s.regs[5].toNat := by omega
  by_cases h : s.regs[20].toNat ≤ s.regs[5].toNat
  all_goals simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,BitVec.ult_eq_decide,BitVec.lt_def,BitVec.le_def,h,ge]

theorem captured_eq (s : CPU) :
    captured s = (reserved s).advance (if carry s then 8 else 4) := by
  rw [captured,capture_bytes]
  have splitCap : execute (saveCode ++ pointers ++ sumGate) s = execute sumGate (reserved s) := by
    simp only [reserved,execute,List.foldl_append]
  rw [splitCap,gate_pc];rfl

theorem start_path (entry s : CPU) (site : s.pc = entry.pc)
    (code : Loaded (imagesAt entry) s.mem) (exec : Executable entry s) (grant : DataGrants capture s) :
    Replay (imagesAt entry) s (beginTrace s) (started s) := by
  have first : Replay (imagesAt entry) s (observations capture s) (captured s) :=
    fragment_replay (fragments entry).1 (by change s.pc = entry.pc+0#64;simpa using site) code exec grant
  have p : (reserved s).pc = entry.pc+46#64 := (initial_effect s).pc.trans (by rw [site])
  have clip (t : CPU) (pc : t.pc = entry.pc+54#64) {e} (path : Replay (imagesAt entry) s e t) :
      Replay (imagesAt entry) t (observations clipEnd t) (execute clipEnd t) :=
    fragment_replay (fragments entry).2.2.1 pc (path.keeps_code code) (path.keeps_exec exec)
      (by rw [bounds_bytes.2.1]; exact ⟨rfl,trivial⟩)
  rw [beginTrace,start_branches]
  by_cases tooBig : carry s
  · rw [if_pos tooBig,if_pos tooBig]
    exact first.append (clip _ (by simp [captured_eq,tooBig,CPU.advance,p,BitVec.add_assoc]) first)
  rw [if_neg tooBig,if_neg tooBig]
  have capPC : (captured s).pc = entry.pc+50#64 := by
    simp [captured_eq,tooBig,CPU.advance,p,BitVec.add_assoc]
  have mid : Replay (imagesAt entry) (captured s) (observations compareCount (captured s)) (counted s) :=
    fragment_replay (fragments entry).2.1 capPC (first.keeps_code code) (first.keeps_exec exec)
      (by rw [bounds_bytes.1];exact ⟨rfl,trivial⟩)
  by_cases fit : within s
  · rw [if_pos fit,if_pos fit,List.append_nil]
    exact first.append mid
  · rw [if_neg fit,if_neg fit]
    have large : ¬(captured s).reg 20#5 ≤ (captured s).reg 5#5 := by
      simp only [captured_eq,Crypto.RISCV64.reg_advance]
      unfold within at fit
      exact fit
    have nextPC : (counted s).pc = entry.pc+54#64 := by
      rw [counted,compare_pc,if_neg large]
      simp [CPU.advance,capPC,BitVec.add_assoc]
    exact first.append (mid.append (clip _ nextPC (first.append mid)))

end Crypto.BlsKeyCacheFill.RISCV64
