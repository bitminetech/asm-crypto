import Proofs.Ed25519PublicKey.RISCV64FieldRAM
import Proofs.Ed25519PublicKey.RISCV64CallerText
import Proofs.Ed25519PublicKey.RISCV64FieldSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.X25519.Mul.RISCV64 (Window fitsWindow keepsWindows)

private abbrev leafWindows : List Window := [⟨11,32,false⟩, ⟨12,32,false⟩, ⟨10,32,true⟩]

structure FieldBytes (s : CPU) : Prop where
  left : Window.permitted ⟨11,32,false⟩ s
  right : Window.permitted ⟨12,32,false⟩ s
  out : Window.permitted ⟨10,32,true⟩ s
  leftRAM : RAMWindow (s.reg 11#5) 32
  rightRAM : RAMWindow (s.reg 12#5) 32
  outRAM : RAMWindow (s.reg 10#5) 32

private theorem leafField_ram {s : CPU} (a : FieldBytes s) :
    ∀ w ∈ leafWindows, RAMWindow (s.reg w.reg) w.bytes := by
  intro w here
  simp only [leafWindows, List.mem_cons, List.mem_nil_iff, or_false] at here
  rcases here with rfl | rfl | rfl
  · exact a.leftRAM
  · exact a.rightRAM
  · exact a.outRAM

private theorem leafField_access {s : CPU} (a : FieldBytes s) :
    ∀ w ∈ leafWindows, w.permitted s := by
  intro w here
  simp only [leafWindows, List.mem_cons, List.mem_nil_iff, or_false] at here
  rcases here with rfl | rfl | rfl
  · exact a.left
  · exact a.right
  · exact a.out

set_option maxRecDepth 8192 in
theorem fieldAdd_fromMemory {s : CPU} {extent : Nat} (bytes : FieldBytes s)
    (text : CallerText FieldOperation.add.image s.pc extent s) (even : s.pc.toNat % 2 = 0)
    (fits : Crypto.Keccak256.byteLength FieldOperation.add.image + 2 ≤ extent) :
    SegmentAccess FieldOperation.add.image FieldOperation.add.program s (execute FieldOperation.add.program s) := by
  have windows : FieldOperation.add.program.all (fun op => fitsWindow leafWindows op && keepsWindows leafWindows op) = true :=
    by decide +kernel
  exact segmentFromLoadedText s.pc [] FieldOperation.add.image [] FieldOperation.add.program
    (by simp [Crypto.Keccak256.byteLength]) even (by simpa only [List.nil_append, List.append_nil] using text.loaded)
    extent text.ram text.exec (by simpa only [Crypto.Keccak256.byteLength, List.flatMap_nil, List.length_nil, Nat.zero_add] using fits) (by unfold ChunkPacked; decide +kernel)
    (dataPermissionsOfWindows s _ _ windows (leafField_access bytes))
    (dataRAMOfWindows s _ _ windows (leafField_ram bytes))

set_option maxRecDepth 8192 in
theorem fieldSub_fromMemory {s : CPU} {extent : Nat} (bytes : FieldBytes s)
    (text : CallerText FieldOperation.sub.image s.pc extent s) (even : s.pc.toNat % 2 = 0)
    (fits : Crypto.Keccak256.byteLength FieldOperation.sub.image + 2 ≤ extent) :
    SegmentAccess FieldOperation.sub.image FieldOperation.sub.program s (execute FieldOperation.sub.program s) := by
  have windows : FieldOperation.sub.program.all (fun op => fitsWindow leafWindows op && keepsWindows leafWindows op) = true :=
    by decide +kernel
  exact segmentFromLoadedText s.pc [] FieldOperation.sub.image [] FieldOperation.sub.program
    (by simp [Crypto.Keccak256.byteLength]) even (by simpa only [List.nil_append, List.append_nil] using text.loaded)
    extent text.ram text.exec (by simpa only [Crypto.Keccak256.byteLength, List.flatMap_nil, List.length_nil, Nat.zero_add] using fits) (by unfold ChunkPacked; decide +kernel)
    (dataPermissionsOfWindows s _ _ windows (leafField_access bytes))
    (dataRAMOfWindows s _ _ windows (leafField_ram bytes))

end Crypto.Ed25519.PublicKey.RISCV64
