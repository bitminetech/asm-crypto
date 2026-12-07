import Proofs.Ed25519PublicKey.CallerGeometry
import Proofs.Ed25519PublicKey.RISCV64CallerEncodeReadBindings

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Crypto.Ed25519.PublicKey (CallerGeometry literalRegion stackAllocation outputRegion)
open Crypto.X25519.Invert (exponentWord)

theorem reboundEncoderStackFloor {s u : CPU} (stack : u.reg 2#5 = reservedStack s 192) :
    reservedStack u 96 = (s.reg 2#5 - 1664#64) + 1152#64 := by
  rw [reservedStack, stack, reservedStack]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem reboundEncodeBounds {s u : CPU}
    (stack : u.reg 2#5 = reservedStack s 192)
    (point : u.reg 11#5 = reservedStack s 192 + 64#64)
    (dst : u.reg 10#5 = s.reg 11#5)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5)) :
    CallerEncodeBounds u := by
  refine ⟨point.trans (congrArg (· + 64#64) stack.symm), ?_⟩
  intro i
  let p := reservedStack u 96 + BitVec.ofNat 64 i.val
  have address : p = (s.reg 2#5 - 1664#64) + BitVec.ofNat 64 (1152 + i.val) := by
    unfold p
    rw [reboundEncoderStackFloor stack, BitVec.add_assoc, ← BitVec.ofNat_add]
  have inside : (stackAllocation .rvLinux (s.reg 2#5)).Contains p := by
    rw [address]
    exact caller_region_contains_offset _ geometry.stackValid _ (by change 1152 + i.val < 1664; have := i.isLt; omega)
  rw [dst]
  change 32 ≤ (p - s.reg 11#5).toNat
  exact stackOutsideSpan p (s.reg 11#5) 32 (outputRegion (s.reg 11#5)) geometry.outputValid 0
    (by change 0 + 32 ≤ 32; decide) (by simp [outputRegion]) (fun h => geometry.stackOutput p ⟨inside, h⟩)

private theorem exponentMember (s : CPU)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (i : Fin 4) (j : Fin 8) :
    (literalRegion .rvLinux s.pc .exponent).Contains
      (s.pc + 6152#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ (geometry.literalExtent .exponent) _ (by
    have hi := i.isLt
    have hj := j.isLt
    change 8 * i.val + j.val < 32
    omega)

private theorem encodePowerCallMemory (s : CPU) :
    (encodePowerEntry s).mem = (encodeSaved s).mem :=
  (encodeCall_args .power (encodeSaved s)).memory

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reboundPowerTable {s u : CPU} {P : Addr → Prop}
    (rootPath : BorrowedPhase P s u)
    (pc : u.pc = s.pc + 3952#64) (stackRoot : u.reg 2#5 = reservedStack s 192)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (readonly : ∀ i : Fin 4, ∀ j : Fin 8,
      let b := s.pc + 6152#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      ((s.mem.perm b).w && !(s.mem.perm b).x) = false)
    (a : EncoderOperands u)
    (literal : ∀ i : Fin 4, s.mem.read64 (s.pc + 6152#64 + BitVec.ofNat 64 (8 * i.val)) = exponentWord i.val) :
    PowerTableBinding (encodePowerEntry u) := by
  let power := encodePowerEntry u
  let floor := s.reg 2#5 - 1664#64
  have exponent : power.reg 11#5 = s.pc + 6152#64 := by
    rw [show power.reg 11#5 = _ from a.exponent, show u.pc = _ from pc, BitVec.add_assoc]
    rfl
  have stack : power.reg 2#5 = floor + 1152#64 := a.powerSP.trans (reboundEncoderStackFloor stackRoot)
  have saved : savedBase power = floor + BitVec.ofNat 64 1040 := by
    rw [savedBase, stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have base : reservedStack power 64 = floor + BitVec.ofNat 64 976 := by
    rw [reservedStack, stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have accum : reservedStack power 64 + 32#64 = floor + BitVec.ofNat 64 1008 := by
    rw [base, BitVec.add_assoc]
    rfl
  have scratch : reservedStack power 64 - 64#64 = floor + BitVec.ofNat 64 912 := by
    rw [base]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have gap (i : Fin 4) (j : Fin 8) (p : Addr) (off n : Nat) (fit : off + n ≤ 1664)
      (pos : p = floor + BitVec.ofNat 64 off) :
      n ≤ (s.pc + 6152#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - p).toNat := by
    apply stackOutsideSpan _ p n (stackAllocation .rvLinux (s.reg 2#5)) geometry.stackValid off fit pos
    intro inStack
    exact geometry.literalStack .exponent _ ⟨exponentMember s geometry i j, inStack⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [exponent]
    have keeps : power.mem.read64 (s.pc + 6152#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.mem.read64 (s.pc + 6152#64 + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      let b := s.pc + 6152#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      have allowed : ((s.mem.perm b).w && !(s.mem.perm b).x) = false := readonly i j
      have savePos : savedBase u = floor + BitVec.ofNat 64 1248 := by
        rw [savedBase, show u.reg 2#5 = _ from stackRoot, reservedStack]
        simp only [floor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      have cell : (encodeSaved u).mem.cells b = u.mem.cells b := by
        rw [encoderSaved_cells]
        exact writeWords_outside _ _ _ _ _ (gap i j (savedBase u) 1248 104 (by decide) savePos)
      obtain ⟨_, trace⟩ := rootPath
      have fromRoot := trace.keepsUnwritable b allowed
      have mem : power.mem = (encodeSaved u).mem := encodePowerCallMemory u
      exact (congrArg (fun m : Arm64.Memory => m.cells b) mem).trans (cell.trans fromRoot)
    exact keeps.trans (literal i)
  · intro i j; rw [exponent]; exact gap i j _ 1040 104 (by decide) saved
  · intro i j; rw [exponent]; exact gap i j _ 976 32 (by decide) base
  · intro i j; rw [exponent]; exact gap i j _ 1008 32 (by decide) accum
  · intro i j; rw [exponent]; exact gap i j _ 912 64 (by decide) scratch

set_option maxRecDepth 8192 in
noncomputable def reboundEncoder_reference (s : CPU) (memEven : s.pc.toNat % 2 = 0)
    (flow : EncoderBodyFlow s) (geom : CallerEncodeBounds s)
    (exp : PowerTableBinding (encodePowerEntry s))
    (xEven : ((encodeXEntry s).reg 1#5).toNat % 2 = 0) (yEven : ((encodeYEntry s).reg 1#5).toNat % 2 = 0) :
    EncodeReferencePlacement s := by
  have bindings := encoderOperands_fromFlow s flow
  have powerEven := encodePowerEntry_pcEven s memEven
  have copy := encoderPowerGeometry s flow bindings geom.point
  have dst := bindings.powerOutput.trans bindings.powerSP.symm
  exact ⟨encoderReadBindings_fromMemory s flow geom powerEven xEven yEven,
    encodePower_reference s memEven copy exp,
    powerOutputAccess_fromCallerStack (encodePowerEntry s) powerEven dst,
    (powerComputed_layout (encodePowerEntry s) powerEven).1, xEven, yEven,
    encoderFinish_fromBounds s flow geom⟩

end Crypto.Ed25519.PublicKey.RISCV64
