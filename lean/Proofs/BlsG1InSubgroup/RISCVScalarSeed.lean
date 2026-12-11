import Proofs.BlsG1InSubgroup.RISCVScalarChildFixed
import Proofs.BlsG1InSubgroup.RISCVScalarContext

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr BorrowAgreement MemorySchedule)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.RISCV64.SailPort (ChunkCodePlacement Machine)
open Crypto.BlsG1Mul.Standard.RISCV64
  (Image ImageGrants imagesAt images_public EntryChildCode EntryLiteral EntryResources entryLiteral addBase)
open Crypto.BlsG1Add.Standard.RISCV64 (poolRegion oneRegion extent)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.BlsG1Double (pointValue coordinates onCurve)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

attribute [local irreducible] addBase runDecoded Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute Crypto.BlsG1Mul.Standard.RISCV64.chosen

def scalarSeed (base : Addr) (s : CPU) : CPU :=
  (scalarAnchor base s).put 2#5 (s.reg 2#5 - 448#64)

private theorem add_extent_pc (a b : CPU) (pc : a.pc = b.pc) (r : Crypto.BlsG1Add.Standard.RISCV64.Image) :
    extent a r = extent b r := by
  have addr : r.addr a = r.addr b := by
    cases r <;> simp only [Crypto.BlsG1Add.Standard.RISCV64.Image.addr,pc]
  exact congrArg (fun start => (⟨start,Crypto.Keccak256.byteLength r.bytes + 2⟩ : Crypto.Baseline.Region)) addr

structure ScalarFixedResources (base : Addr) (original : CPU) : Prop where
  loaded : Loaded (imagesAt (scalarSeed base original)) (scalarSeed base original).mem
  grants : ImageGrants (scalarSeed base original) (scalarSeed base original)
  infinity : EntryLiteral (scalarSeed base original)
  children : EntryChildCode (scalarSeed base original)
  placement : ∀ r : Image, ChunkCodePlacement ((imagesAt (scalarSeed base original)).bytes r)
    ((imagesAt (scalarSeed base original)).address r) (scalarSeed base original).mem
  scalar : Readable original.mem (scalarLiteral base)
  scalarApart : (fullStack original).Disjoint (scalarLiteral base)
  apart : ∀ a, scalarFixed (scalarSeed base original) a → ¬(fullStack original).Contains a
  infinityApart : (fullStack original).Disjoint (entryLiteral (scalarSeed base original))
  poolApart : ∀ op, (fullStack original).Disjoint
    (poolRegion ({scalarSeed base original with pc := addBase (scalarSeed base original).pc} : CPU) op)
  oneApart : (fullStack original).Disjoint
    (oneRegion ({scalarSeed base original with pc := addBase (scalarSeed base original).pc} : CPU))
  codeApart : ∀ r, (fullStack original).Disjoint
    (extent ({scalarSeed base original with pc := addBase (scalarSeed base original).pc} : CPU) r)

theorem ScalarFixedResources.resources {base : Addr} {original s child : CPU} {again : Bool}
    (fixed : ScalarFixedResources base original)
    (entry : ScalarEntry again base s child) (stack : ScalarStackContext original s)
    (align : base.toNat % 8 = 0)
    (frame : ∀ a, (scopeAt base original).protected a → ¬(fullStack original).Contains a →
      s.mem.cells a = original.mem.cells a) :
    EntryResources child ∧ (∀ r : Image,
      ChunkCodePlacement ((imagesAt child).bytes r) ((imagesAt child).address r) child.mem) := by
  let seed := scalarSeed base original
  have pc : child.pc = seed.pc := entry.pc
  have sp : child.reg 2#5 = seed.reg 2#5 := by
    rw [show child.reg 2#5 = s.reg 2#5 from entry.stack,stack.position]
    simp [seed,scalarSeed,Crypto.RISCV64.reg_put]
  have same a (held : scalarFixed seed a) : child.mem.cells a = seed.mem.cells a := by
    rw [entry.memory]
    exact frame a (.inl (.inl ((scalar_fixed_pc seed (scalarAnchor base original) rfl a).mp held)))
      (fixed.apart a held)
  obtain ⟨loaded,grants⟩ := @fixed_loaded seed child pc (fun a h => same a (.inl h)) fixed.loaded fixed.grants
  have inf := fixed_infinity pc sp (fun a h => same a (.inr (.inl h))) fixed.infinity
  have children := fixed_children pc sp same loaded grants fixed.children
  have scalar : Readable s.mem (scalarLiteral base) :=
    RegionCells.readable (fun a held => frame a (.inl (.inr (.inl held))) (fun h => fixed.scalarApart a ⟨h,held⟩))
      fixed.scalar
  have infinityApart : (fullStack original).Disjoint (entryLiteral child) := by
    simpa [entryLiteral,pc] using fixed.infinityApart
  let newAdd := {child with pc := addBase child.pc}
  let oldAdd := {seed with pc := addBase seed.pc}
  have addPC : newAdd.pc = oldAdd.pc := congrArg addBase pc
  have property : EntryResources child := by
    apply scalar_resources_of_geometry entry stack align scalar fixed.scalarApart
      loaded grants inf children infinityApart
    · intro op
      have samePool : poolRegion newAdd op = poolRegion oldAdd op := by
        cases op <;> simp only [poolRegion,addPC]
      change (fullStack original).Disjoint (poolRegion newAdd op)
      rw [samePool]
      exact fixed.poolApart op
    · have sameOne : oneRegion newAdd = oneRegion oldAdd := by simp only [oneRegion,addPC]
      change (fullStack original).Disjoint (oneRegion newAdd)
      rw [sameOne]
      exact fixed.oneApart
    · intro r
      change (fullStack original).Disjoint (extent newAdd r)
      rw [add_extent_pc newAdd oldAdd addPC r]
      exact fixed.codeApart r
  refine ⟨property,fun r => ?_⟩
  have image := images_public child seed pc
  have old := fixed.placement r
  exact ⟨by rw [image]; exact old.window, grants.executable r, by rw [image]; exact old.packed⟩

theorem ScalarFixedResources.phase {base : Addr} {original s : CPU} {again : Bool}
    {env : MemorySchedule (scopeAt base original).protected} {m : Machine} {p : G1 Fp}
    (fixed : ScalarFixedResources base original) (context : FieldContext base original s env m)
    (align : base.toNat % 8 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 (scalarSetupOffset again))
    (point : pointValue (runDecoded (scalarEntry again) s).mem ((runDecoded (scalarEntry again) s).reg 10#5) =
      Crypto.BlsG1Double.coordinates p)
    (curve : onCurve p)
    (frame : ∀ a, (scopeAt base original).protected a → ¬(fullStack original).Contains a →
      s.mem.cells a = original.mem.cells a) :
    ScalarPhaseInput base again original s s env m p := by
  obtain ⟨resources,placement⟩ :=
    fixed.resources (scalar_entry again base s pc) context.memory.scalar align frame
  exact ⟨pc,context.memory.stackPosition,context.memory.originalPointPointer,context.memory.stackValid,
    context.wrapper,context.wrapper,BorrowAgreement.refl _ _,context.ram,resources,placement,
    point,curve,context.board,context.state⟩

#print axioms ScalarFixedResources.phase

end Crypto.BlsG1InSubgroup.RISCV64
