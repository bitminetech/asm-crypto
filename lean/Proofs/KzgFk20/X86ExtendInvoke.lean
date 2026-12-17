import Proofs.KzgFk20.X86ExtendEntry
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.ExtendedCells.X86_64 (coeff poly output table scope incoming fixedRegions)

theorem Gate.fixed_all (a : w.Gate b u) (cfg : w.ExtendSetup b u) (r : Region)
    (hr : r ∈ fixedRegions w.extendProfile w.extendBase u) :
    r.Valid ∧ ∀ p, r.Contains p → ¬(scope w.extendProfile w.extendBase u).exclusive p ∧ (canonical p = true ∧ (w.auth b).readable p) := by
  have split : r = incoming u ∨ r ∈ (fixedRegions w.extendProfile w.extendBase u).tail := List.mem_cons.mp hr
  rcases split with rfl | tail
  · have linkArea : Scratch w.frame (incoming u) := by
      rw [incoming,a.stack]
      exact w.layout.good.link (Nat.le_trans (by decide : 8 ≤ 400) cfg.room)
    refine ⟨linkArea.valid,fun p hp => ⟨?_,a.ready.read p (.inl (.inr
      (w.layout.child p (linkArea.inside p hp))))⟩⟩
    have pos := w.layout.child p (linkArea.inside p hp)
    rintro (mem|tab|pol|out)
    · have enough := Nat.le_trans cfg.room w.layout.good.low_room
      have low := Crypto.HMACSHA256.frame_base_end w.frame.low 8 (by omega)
      have space : 392 ≤ (u.regs.get .rsp).toNat := by rw [a.stack];omega
      have top := Crypto.HMACSHA256.frame_base_end (u.regs.get .rsp) 392 space
      have lt : p.toNat < (u.regs.get .rsp-392#64).toNat + 392 := mem.2
      rw [show (u.regs.get .rsp-392#64).toNat + 392 = _ from top] at lt
      exact Nat.not_lt.mpr hp.1 lt
    · exact w.layout.apart p (.inr (.inl (w.layout.valid.table_inside p (a.table_area ▸ tab)))) pos
    · exact w.layout.apart p (.inr (.inl (w.layout.valid.extended_inside p (a.poly_area ▸ pol)))) pos
    · exact w.layout.apart p (.inr (.inr (.inl (a.output_area ▸ out)))) pos
  exact a.fixed_region cfg r tail

def Gate.invoke (a : w.Gate b u) (cfg : w.ExtendSetup b u) (inp : w.req.Inputs st (view u)) :
    Crypto.Kzg.ExtendedCells.X86_64.Invocation w.extendProfile w.extendBase u := by
  have h := a
  have l := w.layout
  have image := (a.image cfg).code
  have enough := Nat.le_trans cfg.room l.good.low_room
  have low := Crypto.HMACSHA256.frame_base_end w.frame.low 8 (by omega)
  have stack (p) (hp : (Crypto.Kzg.ExtendedCells.X86_64.frame u).Contains p) := l.child p ((a.stack_area cfg).inside p hp)
  have pol (p) (hp : (poly u).Contains p) := l.valid.extended_inside p (a.poly_area ▸ hp)
  have tab (p) (hp : (Crypto.Kzg.ExtendedCells.X86_64.table u).Contains p) := l.valid.table_inside p (a.table_area ▸ hp)
  have wr (p) (hp : (scope w.extendProfile w.extendBase u).exclusive p) := h.ready.write p (a.write_area cfg p hp)
  have rd (p) (hp : (scope w.extendProfile w.extendBase u).exclusive p) : canonical p = true ∧ (w.auth b).readable p := by
    rcases a.write_area cfg p hp with mem | frm
    · exact h.ready.read p (.inl (.inl (.inr mem)))
    · exact h.ready.read p (.inl (.inr frm))
  have apart (p) (fixed : (scope w.extendProfile w.extendBase u).shared p) : ¬(scope w.extendProfile w.extendBase u).exclusive p := by
    obtain ⟨r,hr,hit⟩ := fixed
    exact ((a.fixed_all cfg r hr).2 p hit).1
  have reads (p) (hp : (scope w.extendProfile w.extendBase u).protected p) : canonical p = true ∧ (w.auth b).readable p := by
    rcases hp with ⟨r,hr,hit⟩|ex
    · exact ((a.fixed_all cfg r hr).2 p hit).2
    · exact rd p ex
  exact {
    authority := w.extendAuthority b u
    pc := h.pc
    live := h.live
    stackSpace := by rw [h.stack];omega
    align := by rw [h.stack];have := l.stack;omega
    destinationAligned := by rw [a.table];exact l.aligned.table
    rootsAligned := image.rootsAligned
    inputAligned := image.inputAligned
    orderAligned := image.orderAligned
    strideAligned := image.strideAligned
    rootOrder := image.rootOrder
    reverseOrder := image.reverseOrder
    reverseStride := image.reverseStride
    returnAddress := by rw [h.ret];exact cfg.back
    fixedValid := fun r hr => (a.fixed_all cfg r hr).1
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
    stackPoly := fun p hp => l.apart p (.inr (.inl (pol p hp.2))) (stack p hp.1)
    tablePoly := by rw [a.table_area,a.poly_area];exact fun p hp => l.valid.extended_table p hp.symm
    polyFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inr (.inl hit.1)))
    flagAlign := image.flagAlign
    flagValue := image.flagValue
    frameFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inl hit.1)
    tableFixed := fun r l p hit => apart p ⟨r,l,hit.2⟩ (.inr (.inl hit.1))
    frameTable := fun p hp => l.apart p (.inr (.inl (tab p hp.2))) (stack p hp.1)
    readable := fun p hp => ⟨(reads p hp).1,(reads p hp).2,hp⟩
    writable := fun p hp => ⟨(wr p hp).1,(wr p hp).2,hp⟩
    permissions := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict_scoped _ _
    encoderCode := image.encoderCode
    encoderExecute := image.encoderExecute
    parentCode := image.parentCode
    parentExecute := image.parentExecute
    reversalCode := image.reversalCode
    reversalExecute := image.reversalExecute
    rootsCode := image.rootsCode
    rootsExecute := image.rootsExecute
    multiplyCode := image.multiplyCode
    multiplyExecute := image.multiplyExecute
    generator := image.generator
    radix := image.radix
    modulus := image.modulus
    inverse := image.inverse
    rootExponent := image.rootExponent
    tableOne := image.tableOne
    powerOne := image.powerOne
  }

def Gate.call (a : w.Gate b u) (cfg : w.ExtendSetup b u) (inp : w.req.Inputs st (view u)) :
    Crypto.Kzg.ExtendedCells.X86_64.Call w.extendProfile w.extendBase where
  cpu := u
  ready := a.invoke cfg inp
  image := (a.image cfg).fft.apply (a.invoke cfg inp)
  encoder := (a.image cfg).code.encoder

#print axioms Gate.call

end Session

end Crypto.Kzg.Fk20.X86_64
