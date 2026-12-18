import Proofs.BlsXmd.ARMPath
import Proofs.ARM64.ImportedSerialContract

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
namespace Accelerated
open Crypto.ARM64.SHA (Event)

-- The SHA2 budget is selected only from the public callee register tuple and
-- message length. The paired SHA2 proof makes this count unique across data.
private def Admits (base sp data dest link : Address) (len n : Nat) : Prop :=
  ∃ s t args auth events, Hash base s t args auth events ∧
    s.sp = sp ∧ s.readReg64 .x0 = data ∧ s.readReg64 .x1 = dest ∧
    s.readReg64 .lr = link ∧ args.size = len ∧ events.length = n

open Classical in
noncomputable def budget (base sp data dest link : Address) (len : Nat) : Nat :=
  if h : ∃ n, Admits base sp data dest link len n then h.choose else 0

theorem count {base sp data dest link : Address} {s t : Arm64.State}
    {args : ByteArray} {len : Nat}
    {auth : Authority} {events : List Event} (h : Hash base s t args auth events)
    (stack : s.sp = sp) (input : s.readReg64 .x0 = data) (output : s.readReg64 .x1 = dest)
    (ret : s.readReg64 .lr = link) (size : args.size = len) : events.length = budget base sp data dest link len := by
  have existsCount : ∃ n, Admits base sp data dest link len n :=
    ⟨_, s, t, args, auth, events, h, stack, input, output, ret, size, rfl⟩
  rw [budget, dif_pos existsCount]
  obtain ⟨_, _, _, _, _, other, a, b, c, d, l, n⟩ := existsCount.choose_spec
  exact (congrArg List.length (same_trace h other (size.trans l.symm) (stack.trans a.symm) (input.trans b.symm)
    (output.trans c.symm) (ret.trans d.symm))).trans n


end Accelerated

noncomputable def hashCost (fast : Bool) (base sp input output ret : Address) (n : Nat) :=
  if fast then Accelerated.budget base sp input output ret n
  else 512 + 4000*((n+8)/64 + 1)

theorem HashRun.bound {sc : BorrowScope} {base : Address} {s out : CPU} {a : ByteArray}
    {fast : Bool} {events : List InstructionObservation}
    (run : HashRun sc base s a fast out events) (small : a.size < 2^61) :
    events.length ≤ hashCost fast base s.sp (s.readReg64 .x0) (s.readReg64 .x1)
      (s.readReg64 .lr) a.size := by
  cases run with
  | scalar result =>
    simp only [hashCost,Bool.false_eq_true,if_false]
    rw [serial_observed_length _ _ _ _ result.trace]
    have tiny : a.size < 2^64 := by omega
    have bound := whole_call_code_bound (BitVec.ofNat 64 a.size)
    simpa only [packet,BitVec.toNat_ofNat,Nat.mod_eq_of_lt tiny] using bound
  | fast ran =>
    simp only [List.length_map,hashCost,if_true]
    exact le_of_eq (Accelerated.count ran rfl rfl rfl rfl rfl)

noncomputable def callCost (image : Image) (base sp work : Address)
    (site : HashSite) (size : Nat) (fast : Bool) : Nat :=
  8 + hashCost fast (shaBase image base) sp (work+336#64)
    (work+site.result.zeroExtend 64) (addr base (site.atPC+4)) size

theorem site_count (site : HashSite) (image : Image) (s : CPU) :
    (site.events image s).length = 8 := rfl

theorem site_regs (site : HashSite) (image : Image) (base : Address) (s : CPU) :
    let e := site.entry image base s
    e.sp = s.sp ∧ e.readReg64 .x0 = s.readReg64 .x22+336 ∧
    e.readReg64 .x1 = s.readReg64 .x22+site.result.zeroExtend 64 ∧
    e.readReg64 .lr = addr base (site.atPC+4) := by
  simp (config := {decide := true}) [HashSite.entry,packetState,Arm64.State.setMem,
    Arm64.State.setPC,Arm64.State.writeReg64,Arm64.State.readReg64,RegFile.read,RegFile.write]

#print axioms Accelerated.count
#print axioms HashRun.bound
#print axioms site_count
#print axioms site_regs

end Crypto.BlsXmd.ARM64
