import Proofs.KzgFk20.ARMExtendEntry
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.ExtendedCells.ARM64 (coeff poly output table scope fixedRegions)

theorem Gate.invoke (a : w.Gate b u) (cfg : w.ExtendSetup b u) (inp : w.req.Inputs st (view u)) :
    Crypto.Kzg.ExtendedCells.ARM64.Invocation w.extendBase u := by
  have h := a
  have l := w.layout
  have image := (a.image cfg).code
  have enough := Nat.le_trans cfg.room l.good.low_room

  have stack (p) (hp : (Crypto.Kzg.ExtendedCells.ARM64.frame u).Contains p) := l.child p ((a.stack_area cfg).inside p hp)
  have pol (p) (hp : (poly u).Contains p) := l.valid.extended_inside p (a.poly_area ▸ hp)
  have tab (p) (hp : (Crypto.Kzg.ExtendedCells.ARM64.table u).Contains p) := l.valid.table_inside p (a.table_area ▸ hp)
  have wr (p) (hp : (scope w.extendBase u).exclusive p) := h.ready.write p (a.write_area cfg p hp)
  have rd (p) (hp : (scope w.extendBase u).exclusive p) : u.mem.canRead p 1 = true := by
    rcases a.write_area cfg p hp with mem | frm
    · exact h.ready.read p (.inl (.inl (.inr mem)))
    · exact h.ready.read p (.inl (.inr frm))
  have apart (p) (fixed : (scope w.extendBase u).shared p) : ¬(scope w.extendBase u).exclusive p := by
    obtain ⟨r,hr,hit⟩ := fixed
    exact ((a.fixed_region cfg r hr).2 p hit).1
  exact {
    pc := h.pc
    live := h.live
    rootsAlign := image.rootsAlign
    returnAlign := by rw [h.ret];exact cfg.back
    enoughStack := by rw [h.stack];exact enough
    stackAlign := by rw [h.stack];exact l.stack
    tableAlign := by rw [a.table];exact l.aligned.table
    tableValid := by rw [a.table_area];exact l.valid.table
    polyValid := by rw [a.poly_area];exact l.valid.extended
    polyAligned := by rw [a.extended];exact l.aligned.scratch
    canonicalInput := by rw [a.coeff_area];exact inp.coeff
    coeffAligned := by rw [a.input];exact l.aligned.input
    outputAligned := by rw [a.output];exact l.aligned.output
    outputValid := by rw [a.output_area];exact l.valid.output
    outputPoly := by rw [a.output_area];exact fun p hp => l.valid.scratchOutput p ⟨pol p hp.2,hp.1⟩
    outputTable := by rw [a.output_area];exact fun p hp => l.valid.scratchOutput p ⟨tab p hp.2,hp.1⟩
    stackOutput := by rw [a.output_area];exact fun p hp => l.apart p (.inr (.inr (.inl hp.2))) (stack p hp.1)
    outputFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inr (.inr hit.1)))
    outputRead := fun p v => rd p (.inr (.inr (.inr v)))
    outputWrite := fun p v => wr p (.inr (.inr (.inr v)))
    stackPoly := fun p hp => l.apart p (.inr (.inl (pol p hp.2))) (stack p hp.1)
    tablePoly := by rw [a.table_area,a.poly_area];exact fun p hp => l.valid.extended_table p hp.symm
    polyFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inr (.inl hit.1)))
    flagAlign := image.flagAlign
    flagValue := image.flagValue
    polyRead := fun p v => rd p (.inr (.inr (.inl v)))
    polyWrite := fun p v => wr p (.inr (.inr (.inl v)))
    fixedValid := fun r hr => (a.fixed_region cfg r hr).1
    stackTable := fun p hp => l.apart p (.inr (.inl (tab p hp.2))) (stack p hp.1)
    stackFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inl hit.1)
    tableFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inl hit.1))
    stackRead := fun p v => rd p (.inl v)
    stackWrite := fun p v => wr p (.inl v)
    tableRead := fun p v => rd p (.inr (.inl v))
    tableWrite := fun p v => wr p (.inr (.inl v))
    fixedRead := fun r hr p hit => ((a.fixed_region cfg r hr).2 p hit).2
    code := image.code
    rootsOrderAlignment := image.rootsOrderAlignment
    reversalOrderAlignment := image.reversalOrderAlignment
    reversalStrideAlignment := image.reversalStrideAlignment
    rootsOrder := image.rootsOrder
    reversalOrder := image.reversalOrder
    reversalStride := image.reversalStride
    exponentBytes := image.exponentBytes
    oneBytes := image.oneBytes
    powerOneBytes := image.powerOneBytes
    radixBytes := image.radixBytes
    modulusBytes := image.modulusBytes
    inverseBytes := image.inverseBytes
  }

def Gate.call (a : w.Gate b u) (cfg : w.ExtendSetup b u) (inp : w.req.Inputs st (view u)) :
    Crypto.Kzg.ExtendedCells.ARM64.Call w.extendBase where
  cpu := u
  ready := a.invoke cfg inp
  image := (a.image cfg).code.fft
  encoder := (a.image cfg).code.encoder

#print axioms Gate.call

end Session

end Crypto.Kzg.Fk20.ARM64
