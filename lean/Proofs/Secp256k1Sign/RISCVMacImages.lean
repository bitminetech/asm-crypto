import Proofs.Secp256k1Sign.RISCVMacKeep
import Proofs.Secp256k1Sign.RISCVStableCode
import Proofs.Secp256k1Sign.MacStable

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.HMACSHA256
open Crypto.HMACSHA256.RISCV64
open Crypto.Reference
open Crypto.Baseline (Authority Region)
open Crypto.RISCV64 (CPU callerImage)

set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

open Crypto.RISCV64 (Addr)

def RoutineClear (sp base : Addr) (routine : Routine) :=
  ClearRange sp 992 (routineAddress base routine) routine.image.size

theorem stable_routine {sp base m n routine} (same : Stable m n sp 992)
    (clear : RoutineClear sp base routine) (h : RoutineGrant base routine m) :
    RoutineGrant base routine n :=
  ⟨fun i hi => (same.read8 clear i hi).trans (h.loaded i hi),h.aligned,(same.exec clear).trans h.executable⟩

theorem stable_sha {sp base m n} (same : Stable m n sp 992)
    (away : (work sp 992).Disjoint (callerImage base)) (h : ShaCode base m) : ShaCode base n := by
  have clear : ClearRange sp 992 base Crypto.RISCV64.image.size := ClearRange.region h.valid away
  have short : ClearRange sp 992 base Crypto.RISCV64.codeEnd := by
    intro i hi
    exact clear i (lt_of_lt_of_le hi (by decide +kernel))
  refine ⟨fun i hi => (same.read8 clear i hi).trans (h.loaded i hi),h.aligned,h.valid,
    (Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ (same.range clear)).trans h.readable,
    (same.exec short).trans h.executable,?_⟩
  intro i hi
  have cell := same.range clear i hi
  simpa only [Arm64.Memory.perm,cell] using h.readonly i hi

structure MacImages (base sp : BitVec 64) (s : CPU) : Prop where
  entryCode : RoutineGrant base entry s.mem
  keyCode : RoutineGrant base Crypto.HMACSHA256.RISCV64.key s.mem
  finishCode : RoutineGrant base Crypto.HMACSHA256.RISCV64.finish s.mem
  shaCode : ShaCode (shaAddress base) s.mem
  away : (work sp 992).Disjoint (callerImage (shaAddress base))
  entryClear : RoutineClear sp base entry
  keyClear : RoutineClear sp base Crypto.HMACSHA256.RISCV64.key
  finishClear : RoutineClear sp base Crypto.HMACSHA256.RISCV64.finish

theorem MacImages.transfer {base sp s t} (h : MacImages base sp s)
    (same : Stable s.mem t.mem sp 992) :
    MacImages base sp t := by
  exact { h with
    entryCode := stable_routine same h.entryClear h.entryCode
    keyCode := stable_routine same h.keyClear h.keyCode
    finishCode := stable_routine same h.finishClear h.finishCode
    shaCode := stable_sha same h.away h.shaCode }

end Crypto.Secp256k1.Sign.RISCV64
