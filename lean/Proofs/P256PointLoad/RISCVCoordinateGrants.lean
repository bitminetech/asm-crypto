import Proofs.P256PointLoad.RISCVCoordinatePath
import Proofs.P256PointLoad.RISCVNative

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (Op DataGrants execute dataEvents dataEvents_append data_grants_of_events)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment fragment_replay)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 18500
set_option maxHeartbeats 8500000

def modulusReads (p : Addr) : List Access :=
  [0, 8, 16, 24].map (fun off => Access.read (p + off) .double)

theorem comparison_observations (s : CPU) :
    dataEvents compareModulus s = modulusReads (s.reg 27) := by
  simp (config := {decide := true}) [compareModulus, compareFirst, compareNext, dataEvents, modulusReads, execute,
    Crypto.Poly1305.RISCV64.scalar, Crypto.X25519.Add.RISCV64.scalar, Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]
  all_goals rfl

theorem checked_coordinate_reads (second : Bool) (s : CPU) :
    dataEvents (coordinatePath second) s = coordinateReads (s.reg 18) (inputOffset second) ++ modulusReads (s.reg 27) := by
  let decoded := execute (readCoordinates (inputOffset second)) s
  have lowered := Crypto.AES128CTR.RISCV64.run_core (readCoordinates (inputOffset second)) s
  have pool : decoded.reg 27 = s.reg 27 := by
    change (execute (readCoordinates (inputOffset second)) s).reg 27 = _
    rw [← lowered, aes_coordinates]
    exact coordinate_keeps _ s 27 (by decide) (by decide) (by decide) (by decide) (by decide)
  have pure : ∀ k, dataEvents [errorStatus, reject (rejectOffset second)] k = [] := fun _ => rfl
  rw [coordinatePath, dataEvents_append, coordinate_observations, dataEvents_append,
    comparison_observations decoded, pool, pure, List.append_nil]

theorem lift_grants (ops : List Op) (s : CPU) :
    DataGrants ops s → Crypto.AES128CTR.RISCV64.DataGrants (ops.map Crypto.AES128CTR.RISCV64.Op.core) s := by
  induction ops generalizing s with
  | nil => exact id
  | cons i tail ih =>
    intro allowed
    exact ⟨allowed.1, ih (i.step s) allowed.2⟩

theorem parent_observed {base : Addr} {c : Invocation base} {s : CPU} {off : Nat} {ops : List Op}
    (geometry : SegmentState c s) (site : s.pc = base + BitVec.ofNat 64 off)
    (checked : checkFragment frameImage off (ops.map Crypto.AES128CTR.RISCV64.Op.core) = true)
    (allowed : DataGrants ops s) :
    Native c s (Crypto.AES128CTR.RISCV64.observations (ops.map Crypto.AES128CTR.RISCV64.Op.core) s) (execute ops s) := by
  have cache := geometry.image.code .parent
  have exec : Crypto.Poly1305.RISCV64.CodeGrants frameImage base s := by
    have grant := geometry.image.executable .parent
    refine ⟨c.codeAligned, (allPerm_true_iff _ _ _ _).mpr ?_⟩
    intro j within
    exact (allPerm_true_iff _ _ _ _).mp grant j (by simpa [Image.bytes] using Nat.lt_add_right 2 within)
  have path := fragment_replay checked site cache exec (lift_grants ops s allowed)
  have result : Crypto.P256.ModAdd.RISCV64.execute (ops.map Crypto.AES128CTR.RISCV64.Op.core) s = execute ops s :=
    Crypto.AES128CTR.RISCV64.run_core _ _
  rw [result] at path
  exact Native.segment (i := .parent) geometry path

theorem parent_segment {base : Addr} {c : Invocation base} {s : CPU} {off : Nat} {ops : List Op}
    (geometry : SegmentState c s) (site : s.pc = base + BitVec.ofNat 64 off)
    (checked : checkFragment frameImage off (ops.map Crypto.AES128CTR.RISCV64.Op.core) = true)
    (allowed : DataGrants ops s) :
    ∃ events, Native c s events (execute ops s) :=
  ⟨_, parent_observed geometry site checked allowed⟩

def coordinateTrace (second : Bool) (s : CPU) : List (List Access) :=
  Crypto.AES128CTR.RISCV64.observations ((coordinatePath second).map Crypto.AES128CTR.RISCV64.Op.core) s

theorem coordinate_observed {base : Addr} {c : Invocation base} {s : CPU} (second : Bool)
    (geometry : SegmentState c s) (site : s.pc = base + BitVec.ofNat 64 (checkOffset second))
    (allowed : ∀ event ∈ coordinateReads (s.reg 18) (inputOffset second) ++ modulusReads (s.reg 27),
      event.permitted s.mem = true) :
    Native c s (coordinateTrace second s) (execute (coordinatePath second) s) := by
  have checked : checkFragment frameImage (checkOffset second)
      ((coordinatePath second).map Crypto.AES128CTR.RISCV64.Op.core) = true := by cases second <;> decide +kernel
  apply parent_observed geometry site checked
  apply data_grants_of_events
  rw [checked_coordinate_reads]
  exact allowed

theorem coordinate_native {base : Addr} {c : Invocation base} {s : CPU} (second : Bool)
    (geometry : SegmentState c s) (site : s.pc = base + BitVec.ofNat 64 (checkOffset second))
    (allowed : ∀ event ∈ coordinateReads (s.reg 18) (inputOffset second) ++ modulusReads (s.reg 27),
      event.permitted s.mem = true) :
    ∃ events, Native c s events (execute (coordinatePath second) s) :=
  ⟨_, coordinate_observed second geometry site allowed⟩

end Crypto.P256.PointLoad.RISCV64
