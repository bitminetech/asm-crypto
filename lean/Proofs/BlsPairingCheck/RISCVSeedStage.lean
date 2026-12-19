import Proofs.BlsPairingCheck.RISCVSeedReplay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.RISCV64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copy_prefix zero_prefix loop loop_succ loopObservations
  ReadWindow WriteWindow word_copy_grants word_zero_grants)
open Crypto.BlsMiller.RISCV64 (read_window write_window)
open Crypto.BlsMillerLoop.RISCV64 (seed_copy seed_clear)
open Crypto.RISCV64 (Addr)

theorem limb_allows (s : Crypto.RISCV64.CPU) :
    DataGrants limbSetup s := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem clear_allows (s : Crypto.RISCV64.CPU) :
    DataGrants clearSetup s := by
  exact ⟨rfl, rfl, trivial⟩

def limbStart (s : Crypto.RISCV64.CPU) := runDecoded limbSetup s
def limbStage (s : Crypto.RISCV64.CPU) := loop BlsFp12CyclotomicPow.RISCV64.copyCycle 6 (limbStart s)
def limbEvents (s : Crypto.RISCV64.CPU) := nativeEvents (observations limbSetup s) ++ nativeEvents (loopObservations BlsFp12CyclotomicPow.RISCV64.copyCycle 6 (limbStart s))

theorem limb_path {start : CPU} {s : Crypto.RISCV64.CPU}
    (loaded : Placed start s) (pc : s.pc = start.pc + BitVec.ofNat 64 44)
    (perm : ScopedPermissions sc s.mem) (code : CodeFixed l start)
    (win : Within (copiedRegion (seedDest s) 6) l.scratch)
    (a : CopyAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
      (seedDest s) (oneBase start.pc) 6)
    (aligned : (seedDest s).toNat % 8 = 0) (source : (oneBase start.pc).toNat % 8 = 0) :
    Path start sc s (limbEvents s) (limbStage s) ∧
    SeedBlock s (limbStage s) (16#64 + 18#64) (copyWords (memory s) (seedDest s) (oneBase start.pc) 6) := by
  let t := limbStart s
  obtain ⟨h,fromEq,toEq,cnt⟩ := prepare_limb s start.pc pc
  have mem : t.mem = s.mem := h.mem
  have next : t.pc = start.pc + BitVec.ofNat 64 60 := by
    unfold t limbStart
    rw [h.pc,pc,BitVec.add_assoc]
    rfl

  have front := fragment_exact loaded perm seed_checked.1 pc (limb_allows s)
  have rights : CopyAccess (fun p => t.mem.canRead p 1 = true) (fun p => t.mem.canWrite p 1 = true) (t.reg 30) (t.reg 29) 6 := by
    have ds : t.reg 30 = (seedDest s) := toEq
    have ss : t.reg 29 = (oneBase start.pc) := fromEq
    rw [mem,ds,ss]
    exact a
  have g := seed_copy t 6 (by decide) (by decide) cnt rights
  have ds : t.reg 30 = seedDest s := toEq
  have al : (t.reg 30).toNat % 8 = 0 := (congrArg (fun p : Word => p.toNat % 8) toEq).trans aligned
  have ss : (t.reg 29).toNat % 8 = 0 := (congrArg (fun p : Word => p.toNat % 8) fromEq).trans source
  have keep : Keeps l (stack start).full (memory s) (memory t) := by
    change Keeps l (stack start).full s.mem t.mem
    rw [mem]
    exact .refl _ _ _
  have ready := loaded.keep code front.permissions keep
  have cover : Within (copiedRegion (t.reg 30) 6) l.scratch := by rw [ds];exact win
  have back := copy_replay 60 seed_checked.2.1 ready 6 (perm.preserved front.permissions) code cover next
    (by decide) cnt rights.dest rights.source rights.apart (read_window rights.source ss rights.reads)
    (write_window rights.dest al rights.writes) 6 (by decide)
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g

  have ds : t.reg 30 = (seedDest s) := toEq
  have ss : t.reg 29 = (oneBase start.pc) := fromEq
  rw [mem,ds,ss] at result
  exact result

def clearStart (s : Crypto.RISCV64.CPU) := runDecoded clearSetup s
def clearStage (s : Crypto.RISCV64.CPU) := loop BlsFp12CyclotomicPow.RISCV64.zeroCycle 66 (clearStart s)
def clearEvents (s : Crypto.RISCV64.CPU) := nativeEvents (observations clearSetup s) ++ nativeEvents (loopObservations BlsFp12CyclotomicPow.RISCV64.zeroCycle 66 (clearStart s))

theorem clear_path {start : CPU} {s : Crypto.RISCV64.CPU}
    (loaded : Placed start s) (pc : s.pc = start.pc + BitVec.ofNat 64 78)
    (perm : ScopedPermissions sc s.mem) (code : CodeFixed l start)
    (win : Within (copiedRegion (seedDest s + 48#64) 66) l.scratch)
    (v : (copiedRegion (seedDest s + 48#64) 66).Valid)
    (wr : Allows (fun p => s.mem.canWrite p 1 = true) (copiedRegion (seedDest s + 48#64) 66))
    (aligned : (seedDest s + 48#64).toNat % 8 = 0) :
    Path start sc s (clearEvents s) (clearStage s) ∧
    SeedBlock s (clearStage s) (8#64 + 12#64) (writeWords (memory s) (seedDest s + 48#64) (fun _ => 0#64) 66) := by
  let t := clearStart s
  obtain ⟨h,toEq,cnt⟩ := prepare_clear s
  have mem : t.mem = s.mem := h.mem
  have next : t.pc = start.pc + BitVec.ofNat 64 86 := by
    unfold t clearStart
    rw [h.pc,pc,BitVec.add_assoc]
    rfl

  have front := fragment_exact loaded perm seed_checked.2.2.1 pc (clear_allows s)
  have ds : t.reg 30 = (seedDest s + 48#64) := toEq
  have valid : (copiedRegion (t.reg 30) 66).Valid := by
    rw [ds]
    exact v
  have writable : Allows (fun p => t.mem.canWrite p 1 = true) (copiedRegion (t.reg 30) 66) := by
    rw [mem,ds]
    exact wr
  have small : 66 ≤ 72 := by decide
  have pos : 0 < 66 := by decide
  have g := seed_clear t 66 small pos cnt
  have keep : Keeps l (stack start).full (memory s) (memory t) := by
    change Keeps l (stack start).full s.mem t.mem
    rw [mem]
    exact .refl _ _ _
  have ready := loaded.keep code front.permissions keep
  have cover : Within (copiedRegion (t.reg 30) 66) l.scratch := by rw [ds];exact win
  have al : (t.reg 30).toNat % 8 = 0 := (congrArg (fun p : Word => p.toNat % 8) ds).trans aligned
  have back := zero_replay 86 seed_checked.2.2.2 ready 66 (perm.preserved front.permissions) code cover next
    small cnt valid (write_window valid al writable) 66 (by decide)
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g

  rw [mem,ds] at result
  exact result

#print axioms limb_allows
#print axioms clear_allows
#print axioms limb_path
#print axioms clear_path

end Crypto.BlsPairingCheck.RISCV64
