import Proofs.Ed25519Sign.X86SumGeometry

namespace Crypto.Ed25519.Sign.X86_64.Sum

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64.Multiply (slice_members)
open Crypto.Ed25519.ScalarReduce.X86_64 (poolRegion)
open Crypto.Ed25519.ScalarAdd.X86_64 (instructions code coreClobbered addressRegisters)
open Crypto.Ed25519.ScalarAdd.X86_64.Standard
  (Invocation leftRegion rightRegion resultRegion modulusRegion linkRegion scopeAt clipped Readable
    serial expected Result serialResult)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

set_option maxRecDepth 3000
set_option maxHeartbeats 300000

structure Signature {profile base scope initial} (root : EntryInput profile base scope initial) : Prop where
  extent : (signatureRegion initial).Valid
  aligned : (initial.regs.get .rdx).toNat % 8 = 0
  owns : ∀ p, (signatureRegion initial).Contains p → scope.exclusive p
  read : ∀ p, (regionSlice (signatureRegion initial) 32 32).Contains p → root.physical.readable p
  write : ∀ p, (signatureRegion initial).Contains p → root.physical.writable p
  apart : (signatureRegion initial).Disjoint (frame initial)

structure Ready {profile base scope initial} (root : EntryInput profile base scope initial) (s : Cpu) where
  parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64
  modulusPtr : s.regs.get .r12 = modulusBase base
  signaturePtr : s.regs.get .rbp = initial.regs.get .rdx
  pc : s.rip = base + 281#64
  live : s.ms = none
  target : canonical (address base) = true
  returnWord : (childEntry .scalarAdd s).mem.readSize .q ((childEntry .scalarAdd s).regs.get .rsp) = base + 309#64
  text : Reduction.Resources base scope root.physical (childEntry .scalarAdd s)
  signature : Signature root
  leftBound : (readLimbs (childEntry .scalarAdd s).mem (s.regs.get .rsp + 256#64)).value <
    (readLimbs (childEntry .scalarAdd s).mem (modulusBase base)).value
  rightBound : (readLimbs (childEntry .scalarAdd s).mem (s.regs.get .rsp + 128#64)).value <
    (readLimbs (childEntry .scalarAdd s).mem (modulusBase base)).value

def Ready.call {profile base scope initial root s} (c : @Ready profile base scope initial root s) :
    Invocation instructions 136 (address base) := by
  let t := childEntry .scalarAdd s
  have shape := dispatch_shape base s c.pc c.live c.target
  have geom := regions base initial s c.parentStack c.modulusPtr c.signaturePtr c.pc c.live c.target
  have link := geom.1
  have left := geom.2.1
  have right := geom.2.2.1
  have modulus := geom.2.2.2.1
  have result := geom.2.2.2.2
  have rd (off len : Nat) (fit : off + len ≤ 1712) :
      Readable (regionSlice (frame initial) off len) root.physical :=
    ⟨regionSlice_valid _ _ _ root.frameValid fit, fun p h =>
      ⟨root.canonical p (.inr (slice_members root off len fit p h)),
       root.readFrame p (root.framePart off len fit p h)⟩⟩
  have sig (p : Val) (h : (resultRegion t).Contains p) : (signatureRegion initial).Contains p :=
    regionSlice_inside _ 32 32 c.signature.extent (by change 32 + 32 ≤ 64; decide) p (result ▸ h)
  have separate (off n : Nat) (fit : off+n ≤ 1712) :
      (resultRegion t).Disjoint (regionSlice (frame initial) off n) :=
    fun p h => c.signature.apart p ⟨sig p h.1, root.framePart off n fit p h.2⟩
  have stackNat (off : Nat) (fit : off ≤ 1712) (len : Nat) :
      (regionSlice (frame initial) off len).base.toNat + (1712 - off) = (initial.regs.get .rsp).toNat := by
    change (regionSlice (Crypto.HMACSHA256.stackRegion (initial.regs.get .rsp) 1712) off len).base.toNat + _ = _
    rw [stackRegion_slice _ _ _ _ fit]
    exact frame_base_end _ _ (by have := root.stackSpace; omega)
  have text := c.text.code .addition
  rw [code_place base] at text
  refine {
    cpu := t
    authority := root.physical
    pc := shape.1
    image := text.bytes
    live := shape.2.2.1
    stackAligned := ?_
    leftAligned := ?_
    rightAligned := ?_
    modulusAligned := ?_
    resultAligned := ?_
    codeExtent := text.valid
    resultExtent := result.symm ▸ regionSlice_valid _ 32 32 c.signature.extent (by change 32 + 32 ≤ 64; decide)
    resultLeft := left.symm ▸ separate 1432 32 (by decide)
    resultRight := right.symm ▸ separate 1304 32 (by decide)
    resultCode := fun p h => root.sharedStable p (text.owned p h.2) (c.signature.owns p (sig p h.1))
    resultModulus := fun p h => root.sharedStable p (c.text.tableOwned p (modulus ▸ h.2)) (c.signature.owns p (sig p h.1))
    resultLink := link.symm ▸ separate 1168 8 (by decide)
    modulusLength := by decide
    left := left.symm ▸ rd 1432 32 (by decide)
    right := right.symm ▸ rd 1304 32 (by decide)
    modulus := modulus.symm ▸ ⟨c.text.tableValid, fun p h =>
      ⟨root.canonical p (.inl (c.text.tableOwned p h)), c.text.tableRead p h⟩⟩
    link := link.symm ▸ rd 1168 8 (by decide)
    outputRead := fun p h => ⟨root.canonical p (.inr (c.signature.owns p (sig p h))), c.signature.read p (result ▸ h)⟩
    outputWrite := fun p h => ⟨root.canonical p (.inr (c.signature.owns p (sig p h))), c.signature.write p (sig p h)⟩
    codeAccess := fun p h => ⟨root.canonical p (.inl (text.owned p h)), text.exec p h⟩
    returnCanonical := ?_
    leftBound := ?_
    rightBound := ?_ }
  · have h := stackNat 1168 (by decide) 8
    rw [← link] at h
    have a := root.stackAligned
    change (t.regs.get .rsp).toNat + (1712 - 1168) = (initial.regs.get .rsp).toNat at h
    omega
  · change (leftRegion t).base.toNat % 8 = 0
    rw [left]
    have h := stackNat 1432 (by decide) 32
    have a := root.stackAligned
    omega
  · change (rightRegion t).base.toNat % 8 = 0
    rw [right]
    have h := stackNat 1304 (by decide) 32
    have a := root.stackAligned
    omega
  · change (modulusRegion 136 t).base.toNat % 8 = 0
    rw [modulus]; exact c.text.tableAligned
  · rw [shape.2.2.2.2.2.2, c.signaturePtr]
    exact Crypto.Poly1305.RISCV64.aligned_add _ _ c.signature.aligned (by decide)
  · rw [c.returnWord]
    exact root.canonical _ (root.ownsText 309 (by decide +kernel))
  · rw [shape.2.2.2.1, shape.2.2.2.2.2.1, c.modulusPtr]
    exact c.leftBound
  · rw [shape.2.2.2.2.1, shape.2.2.2.2.2.1, c.modulusPtr]
    exact c.rightBound

@[simp] theorem Ready.cpu {profile base scope initial root s}
    (c : @Ready profile base scope initial root s) : c.call.cpu = childEntry .scalarAdd s := by
  unfold Ready.call
  rfl

attribute [local irreducible] Ready.call

theorem Ready.scoped {profile base scope initial root s} (c : @Ready profile base scope initial root s) :
    ScopedAuthority scope (clipped c.call).authority := by
  obtain ⟨link, left, right, modulus, result⟩ :=
    regions base initial s c.parentStack c.modulusPtr c.signaturePtr c.pc c.live c.target
  rw [← c.cpu] at link left right modulus result
  have inner := (clipped c.call).permissions
  have write (p : Val) (h : (scopeAt instructions 136 (address base) c.call.cpu).exclusive p) : scope.exclusive p :=
    c.signature.owns p (regionSlice_inside _ 32 32 c.signature.extent (by change 32 + 32 ≤ 64; decide) p (result ▸ h))
  have read (p : Val) (h : (scopeAt instructions 136 (address base) c.call.cpu).protected p) : scope.protected p := by
    rcases h with (h | h | h | h | h) | h
    · have text := c.text.code .addition
      rw [code_place base] at text
      exact .inl (text.owned p h)
    · exact .inr (slice_members root 1168 8 (by decide) p (link ▸ h))
    · exact .inr (slice_members root 1432 32 (by decide) p (left ▸ h))
    · exact .inr (slice_members root 1304 32 (by decide) p (right ▸ h))
    · exact .inl (c.text.tableOwned p (modulus ▸ h))
    · exact .inr (write p h)
  exact ⟨fun p h => read p (inner.read p h), fun p h => write p (inner.write p h),
    fun p h => read p (inner.exec p h)⟩

open Crypto.X86_64 (savedReg)
open Crypto.Ed25519.ScalarAdd.X86_64 (operands_checked)
open Crypto.AES128CTR.X86_64 (PublicRegisters)
open private lea_based lea_relative mov_effect from Proofs.Ed25519Sign.X86Stages

private theorem setup_saved (base : Val) (s : Cpu)
    (pc : s.rip = base + 281#64) (live : s.ms = none)
    (target : canonical (address base) = true) (i : Fin 6) :
    (childEntry .scalarAdd s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  rw [child_dispatch_model .scalarAdd base s pc live target]
  fin_cases i <;>
    simp (config := {decide := true}) [stageSetup, Crypto.ChaCha20.X86_64.execute,
      lea_based, lea_relative, mov_effect, live, savedReg, Regs.get_set_ne]

open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (authorized_event)
open private local_frame from Proofs.Ed25519ScalarAdd.X86Call

private theorem useReplay {bytes : List (Array UInt8)} {base : Val} {scope auth before after ops events}
    (path : Crypto.Ed25519.ScalarAdd.X86_64.Replay bytes base auth before ops events after)
    (rights : ScopedAuthority scope auth)
    (owned : ∀ j < byteLength bytes, scope.protected (base + BitVec.ofNat 64 j)) :
    Replay scope before events after := by
  induction path with
  | nil => exact .nil _
  | @step s out i code events data live fetched form observed grants later ih =>
    have access := authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
      (fun a seen p h => (grants.2 a seen p h).2)
    have effects : SafeEffect s i data := ⟨local_frame form live,
      fun m => Crypto.Ed25519.ScalarAdd.X86_64.local_memory_effect s m i data form live observed⟩
    exact .step ⟨Crypto.P256.ModAdd.X86_64.decodeChunk, bytes, base, owned, fetched⟩ live effects access ih

structure Completed {profile base scope initial} {root : EntryInput profile base scope initial}
    {s : Cpu} (c : Ready root s) (out : Cpu) : Prop where
  result : Result c.call (expected c.call.cpu) out
  pc : out.rip = base + 309#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  frame : ∀ p, ¬(scopeAt instructions 136 (address base) c.call.cpu).exclusive p →
    out.mem.read p = c.call.cpu.mem.read p

theorem pairedChild {profile base scope initial other}
    {a : EntryInput profile base scope initial} {b : EntryInput profile base scope other}
    {s t} (c : Ready a s) (d : Ready b t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (sig : initial.regs.get .rdx = other.regs.get .rdx) :
    ∃ u v events, Replay scope c.call.cpu events u ∧ Replay scope d.call.cpu events v ∧
      events.length ≤ 29 ∧ Completed c u ∧ Completed d v := by
  have build {initial p} {root : EntryInput profile base scope initial} (r : Ready root p) :
      ∃ events, Crypto.Ed25519.ScalarAdd.X86_64.Replay instructions (address base)
        (clipped r.call).authority r.call.cpu code events (serial r.call.cpu) ∧
      Replay scope r.call.cpu events (serial r.call.cpu) ∧ Completed r (serial r.call.cpu) := by
    obtain ⟨events, path, result⟩ := serialResult r.call
    have text := (r.text.code .addition)
    rw [code_place base] at text
    have shape := dispatch_shape base p r.pc r.live r.target
    have ret : r.call.cpu.mem.readSize .q (r.call.cpu.regs.get .rsp) = base + 309#64 := by
      simpa only [r.cpu] using r.returnWord
    have preserved (i : Fin 6) : r.call.cpu.regs.get (savedReg i) = p.regs.get (savedReg i) := by
      rw [r.cpu]
      exact setup_saved base p r.pc r.live r.target i
    refine ⟨events, path, useReplay path r.scoped text.fetch,
      ⟨result, result.returns.trans ret, ?_, fun i => (result.regs _ ?_).trans (preserved i), ?_⟩⟩
    · rw [result.stack, r.cpu, shape.2.1, BitVec.sub_add_cancel]
    · fin_cases i <;> decide +kernel
    · intro q outside
      have rights := (clipped r.call).permissions
      have codeOwned j fit := rights.exec _ ((clipped r.call).codeAuthority.code j fit).2
      exact (useReplay path rights codeOwned).frame q outside
  obtain ⟨events, rawC, cp, cc⟩ := build c
  obtain ⟨eventsD, rawD, dp, dc⟩ := build d
  have l := dispatch_shape base s c.pc c.live c.target
  have r := dispatch_shape base t d.pc d.live d.target
  have table : s.regs.get .r12 = t.regs.get .r12 := c.modulusPtr.trans d.modulusPtr.symm
  have signature : s.regs.get .rbp = t.regs.get .rbp := c.signaturePtr.trans (sig.trans d.signaturePtr.symm)
  have same : PublicRegisters addressRegisters c.call.cpu d.call.cpu := by
    rw [c.cpu, d.cpu]
    refine ⟨l.1.trans r.1.symm, ?_⟩
    intro reg hit
    simp only [addressRegisters, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with h | h | h | h | h <;> subst reg
    · exact l.2.2.2.2.2.2.trans (signature ▸ r.2.2.2.2.2.2.symm)
    · exact l.2.2.2.1.trans (stack ▸ r.2.2.2.1.symm)
    · exact l.2.2.2.2.1.trans (stack ▸ r.2.2.2.2.1.symm)
    · exact l.2.2.2.2.2.1.trans (table ▸ r.2.2.2.2.2.1.symm)
    · exact l.2.1.trans (stack ▸ r.2.1.symm)
  have trace := Crypto.Ed25519.ScalarAdd.X86_64.Replay.public_trace rawC rawD operands_checked same
  have bound : events.length ≤ 29 := by rw [rawC.event_count]; decide +kernel
  exact ⟨_, _, _, cp, trace.symm ▸ dp, bound, cc, dc⟩

#print axioms pairedChild
#print axioms Ready.call
#print axioms Ready.scoped

end Crypto.Ed25519.Sign.X86_64.Sum
