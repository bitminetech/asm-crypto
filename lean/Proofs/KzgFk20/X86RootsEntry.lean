import Proofs.KzgFk20.Stages
import Proofs.KzgFk20.X86Prefix
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

import Proofs.KzgProofImpl.X86RootBudget
import Proofs.KzgRootsOfUnity.Qualified.X86Borrow
namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow (limb)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrSub (modulus)

structure FkImage (base : Val) (s : Cpu) (authority : Authority) : Prop where
  image : ∀ r : Wrapper, loaded r.bytes (r.address base) s
  codeExec : ∀ r : Wrapper, ∀ j < byteLength r.bytes,
    canonical (r.address base + BitVec.ofNat 64 j) = true ∧ authority.executable (r.address base + BitVec.ofNat 64 j)
  multiplyImage : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) s
  multiplyExec : ∀ j < byteLength Crypto.Kzg.FrMul.x86Instructions,
    canonical (multiplyBase base + BitVec.ofNat 64 j) = true ∧ authority.executable (multiplyBase base + BitVec.ofNat 64 j)
  imageAlign : base.toNat % 8 = 0
  fixedValid : ∀ r ∈ (fixedRegions base s).tail, r.Valid
  generatorValue : s.mem.readSize .q (generatorLiteral base).base = 7#64
  radix : (readLimbs s.mem (Crypto.Kzg.FrFromU64.X86_64.radixRegion (fromU64Base base)).base).value =
    Crypto.Kzg.FrFromU64.radixSquared
  modulusBytes : pack (Crypto.Kzg.FrMul.X86_64.correctionConstants s (multiplyBase base)) = modulus
  inverse : Crypto.Kzg.FrMul.X86_64.constantWord s (multiplyBase base) 32 = BitVec.ofNat 64 negInverse
  exponentBytes : ∀ i : Fin 4,
    s.mem.readSize .q (poolAddress base + BitVec.ofNat 64 (8 * i.val)) = limb modulusMinusOne i.val
  oneBytes : readLimbs s.mem (tableOnePool base).base = oneWords
  powerOneBytes : readLimbs s.mem (Crypto.Kzg.FrPow.X86_64.linkedOne (powerBase base)).base = oneWords
  read : ∀ r ∈ (fixedRegions base s).tail, ∀ p, r.Contains p → canonical p = true ∧ authority.readable p
  literal : s.mem.readSize .q (s.regs.get .rdi) = 128#64
  aligned : (s.regs.get .rdi).toNat % 8 = 0
  fixed : ∀ r ∈ (fixedRegions base s).tail, ∀ p, r.Contains p → ¬(stackArea s).Contains p ∧ ¬(tableArea s 128).Contains p

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64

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
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (stackArea tableArea linkArea)

abbrev rootBase (w : Session) := receiver w.adx w.base .roots

structure RootsSetup (w : Session) (b : Bool) (m : Arm64.Memory) : Prop where
  room : 336 ≤ w.frame.child
  target : Targets w
  back : canonical (link w.base .roots) = true
  image : ∀ u : Cpu, w.StableAt m u → u.rip = w.rootBase → u.regs.get .rsp = w.frame.low - 8#64 →
    u.regs.get .rdi = w.order → u.regs.get .rsi = w.req.roots.base →
    Crypto.Kzg.RootsOfUnity.Qualified.X86_64.FkImage w.rootBase u (w.auth b)

theorem IntoRoots.scratch (a : w.IntoRoots b s u es e) (enough : 336 ≤ w.frame.child) :
    Scratch w.frame (stackArea u) := by
  rw [stackArea,Crypto.HMACSHA256.stackRegion,a.stack,BitVec.sub_sub]
  exact w.layout.good.slice (below := 336) (by decide) enough

theorem IntoRoots.table (a : w.IntoRoots b s u es e) : tableArea u 128 = w.req.roots := by
  rw [tableArea,a.arg1];rfl

structure ToRoots (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s u : Cpu) (es : Events) : Prop where
  launch : w.IntoRoots b s u es 128
  stable : w.StableAt m u
  keep : Preserved w.req w.frame (view s) (view u)
  data : Building w.req st m (view u) 128
  setup : w.RootsSetup b m

theorem Padded.enter (a : w.Padded b st m s) (setup : w.RootsSetup b m) :
    w.ToRoots b st m s (w.rootsEntry s) (w.rootsEvents s) := by
  have go := a.here.enter_roots setup.target
  obtain ⟨keep,still⟩ := child_preserves w.layout go.store
  exact ⟨go,a.stable.parent go.path keep,keep,a.data.move w.layout.valid (Nat.le_refl 128) still,setup⟩

def ToRoots.invoke (a : w.ToRoots b st m s u es) : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Invocation w.rootBase u 128 := by
  have h := a.launch
  have l := w.layout
  have k := a.setup.image u a.stable h.pc h.stack h.arg0 h.arg1
  have inside (p) (hp : (stackArea u).Contains p) := l.child p ((h.scratch a.setup.room).inside p hp)
  have table (p) (hp : (tableArea u 128).Contains p) := l.valid.roots_inside p (h.table ▸ hp)
  have sep : (stackArea u).Disjoint (tableArea u 128) :=
    fun p hp => l.apart p (.inr (.inl (table p hp.2))) (inside p hp.1)
  have enough := Nat.le_trans a.setup.room l.good.low_room
  have inc : Scratch w.frame (linkArea u) := by
    rw [linkArea,h.stack];exact l.good.link a.setup.target.room
  have low := Crypto.HMACSHA256.frame_base_end w.frame.low 8 (by omega)
  have separate : (stackArea u).Disjoint (linkArea u) := by
    have space : 328 ≤ (u.regs.get .rsp).toNat := by rw [h.stack];omega
    have top := Crypto.HMACSHA256.frame_base_end (u.regs.get .rsp) 328 space
    intro p hp
    have lt : p.toNat < (u.regs.get .rsp-328#64).toNat + 328 := hp.1.2
    rw [show (u.regs.get .rsp-328#64).toNat + 328 = _ from top] at lt
    exact Nat.not_lt.mpr hp.2.1 lt
  have casesFixed (r) (hr : r ∈ Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions w.rootBase u) :
      r = linkArea u ∨ r ∈ (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions w.rootBase u).tail := List.mem_cons.mp hr
  refine {
    authority := w.auth b
    pc := h.pc
    live := h.live
    validOrder := ⟨7,by decide,by decide,rfl⟩
    input := k.literal
    inputAlign := k.aligned
    image := k.image
    codeExec := k.codeExec
    multiplyImage := k.multiplyImage
    multiplyExec := k.multiplyExec
    stackSpace := by rw [h.stack];omega
    align := by rw [h.stack];have := l.stack;omega
    tableAlign := by rw [h.arg1];exact l.aligned.roots
    imageAlign := k.imageAlign
    link := by rw [h.ret];exact a.setup.back
    tableValid := by rw [h.table];exact l.valid.roots
    fixedValid := by
      intro r hr
      rcases casesFixed r hr with rfl|q
      · exact inc.valid
      · exact k.fixedValid r q
    stackFixed := by
      intro r hr
      rcases casesFixed r hr with rfl|q
      · exact separate
      · exact fun p hp => (k.fixed r q p hp.2).1 hp.1
    tableFixed := by
      intro r hr
      rcases casesFixed r hr with rfl|q
      · exact fun p hp => l.apart p (.inr (.inl (table p hp.1))) (l.child p (inc.inside p hp.2))
      · exact fun p hp => (k.fixed r q p hp.2).2 hp.1
    stackTable := sep
    readable := by
      rintro p (⟨r,hr,hp⟩|stack|out)
      · rcases casesFixed r hr with rfl|q
        · exact h.ready.read p (.inl (.inr (l.child p (inc.inside p hp))))
        · exact k.read r q p hp
      · exact h.ready.read p (.inl (.inr (inside p stack)))
      · exact h.ready.read p (.inl (.inl (.inr (.inl (table p out)))))
    writable := by
      rintro p (stack|out)
      · exact h.ready.write p (.inr (inside p stack))
      · exact h.ready.write p (.inl (.inl (table p out)))
    generatorValue := k.generatorValue
    radix := k.radix
    modulusBytes := k.modulusBytes
    inverse := k.inverse
    exponentBytes := k.exponentBytes
    oneBytes := k.oneBytes
    powerOneBytes := k.powerOneBytes
  }

#print axioms ToRoots.invoke

end Session

end Crypto.Kzg.Fk20.X86_64
