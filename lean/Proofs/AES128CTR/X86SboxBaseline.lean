import Proofs.AES128CTR.X86EncryptRoundGeometry
import Proofs.AES128CTR.X86LeafGeometry
import Proofs.AES128CTR.X86SboxLeafReplay
import Proofs.AES128CTR.X86Schedule
import Proofs.AES128CTR.X86PlatformFrame
import Proofs.AES128CTR.SboxReference
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.X86_64 (Event ReportedAccess savedReg byteView_read64 platformState)

def sboxScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := codeBytes base p
  exclusive p := (sboxFrameRegion s).Contains p ∨ (planeRegion (s.regs.get .rdi)).Contains p

structure SboxInvocation (base : Val) where
  cpu : Cpu
  authority : Authority
  stackAvailable : 352 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  stackValid : (sboxFrameRegion cpu).Valid
  dataAligned : (cpu.regs.get .rdi).toNat % 8 = 0
  dataValid : (planeRegion (cpu.regs.get .rdi)).Valid
  apart : (sboxFrameRegion cpu).Disjoint (planeRegion (cpu.regs.get .rdi))
  stackRead : ∀ p, (sboxFrameRegion cpu).Contains p → Readable authority p
  stackWrite : ∀ p, (sboxFrameRegion cpu).Contains p → 352 > (p - sboxStack cpu).toNat → Writable authority p
  dataRead : ∀ p, (planeRegion (cpu.regs.get .rdi)).Contains p → Readable authority p
  dataWrite : ∀ p, (planeRegion (cpu.regs.get .rdi)).Contains p → Writable authority p
  pc : cpu.rip = sboxPC base 0
  live : cpu.ms = none
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  image : canonicalSpan base (literalsOffset + literals.size)
  code : CtrCodeLoaded base cpu
  executable : ∀ p, codeBytes base p → authority.executable p
  codeApart : ∀ p, codeBytes base p → ¬ (sboxScope base cpu).exclusive p

def SboxInvocation.proofAuthority {base : Val} (c : SboxInvocation base) : Authority :=
  let scope := sboxScope base c.cpu
  ⟨fun p => c.authority.readable p ∧ scope.protected p,
   fun p => c.authority.writable p ∧ scope.exclusive p,
   fun p => c.authority.executable p ∧ scope.shared p⟩

private theorem sbox_code_authority {base : Val} (c : SboxInvocation base) :
    CtrCodeAuthority base c.proofAuthority := by
  intro r
  refine ⟨?_, ?_⟩
  · intro i hi
    have occupied : codeBytes base (r.address base + BitVec.ofNat 64 i) := ⟨r, i, hi, rfl⟩
    refine ⟨?_, ⟨c.executable _ occupied, occupied⟩⟩
    have fit : r.offset + i ≤ literalsOffset + literals.size := by
      have span : r.offset + byteLength r.bytes ≤ literalsOffset + literals.size := by
        cases r <;> decide +kernel
      omega
    simpa only [CtrRoutine.address, BitVec.ofNat_add, BitVec.add_assoc] using c.image _ fit
  · exact fun p e w => c.codeApart p e.2 w.2

private theorem sbox_proof_scoped {base : Val} (c : SboxInvocation base) :
    ScopedAuthority (sboxScope base c.cpu) c.proofAuthority :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl h.2⟩

private theorem sbox_schedule_raw {base : Val} {c : SboxInvocation base}
    {env : Crypto.X86_64.Environment (sboxScope base c.cpu)} {tick s events out}
    (run : CtrScheduledRun base c.proofAuthority env tick s events out) :
    CtrScheduledRun base c.authority env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form seen grants safe _ later =>
    refine .step live fetched form seen ⟨?_, ?_⟩ safe later
    · intro p hp
      exact ⟨(grants.1 p hp).1, (grants.1 p hp).2.1⟩
    · intro a ha p hp
      obtain ⟨canonical, grant⟩ := grants.2 a ha p hp
      refine ⟨canonical, ?_⟩
      cases flag : a.write <;> rw [flag] at grant <;> exact grant.1

def SboxInvocation.Environment {base : Val} (call : SboxInvocation base) :=
  Crypto.X86_64.Environment (sboxScope base call.cpu)

structure SboxCallResult {base : Val} (call : SboxInvocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = 0#64
  returns : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  platform : platformState out = platformState call.cpu
  output : sboxLanes (fun i => out.mem.readSize .q (laneAddress (call.cpu.regs.get .rdi) i)) =
    Crypto.Reference.aes128Sbox (sboxLanes (sourcePlanes call.cpu))
  frame : ∀ p, (sboxScope base call.cpu).protected p → 352 ≤ (p - sboxStack call.cpu).toNat →
    ¬(planeRegion (call.cpu.regs.get .rdi)).Contains p → out.mem.read p = call.cpu.mem.read p

private theorem sbox_permissions {base : Val} (call : SboxInvocation base) :
    SboxPermissions call.proofAuthority call.cpu := by
  let s := call.cpu
  let a := call.proofAuthority
  let region := sboxFrameRegion s
  have origin : sboxStack s + 320#64 = leafStack s := BitVec.sub_add_cancel _ _
  have reads (off : Nat) (fit : off + 8 ≤ 360) :=
    data_read_of_region a region call.stackValid (fun p h => ⟨(call.stackRead p h).1, (call.stackRead p h).2, .inr (.inl h)⟩) off 8 fit
  have writes (off : Nat) (fit : off + 8 ≤ 352) :
      Crypto.Poly1305.X86_64.DataPermitted a ⟨true, sboxStack s + BitVec.ofNat 64 off, 8⟩ := by
    intro p member
    obtain ⟨k, inside, rfl⟩ := member
    change k < 8 at inside
    have hit := caller_region_contains_offset region call.stackValid (off + k) (by change _ < 360; omega)
    have delta : ((sboxStack s + BitVec.ofNat 64 (off + k)) - sboxStack s).toNat < 352 := by
      rw [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using (show Writable a _ from ⟨(call.stackWrite _ hit delta).1, (call.stackWrite _ hit delta).2, .inl hit⟩)
  constructor
  · intro i
    rw [← origin, BitVec.add_assoc, ← show BitVec.ofNat 64 320 = 320#64 from rfl, ← BitVec.ofNat_add]
    exact writes _ (by have := i.isLt; omega)
  · intro i
    rw [← origin, BitVec.add_assoc, ← show BitVec.ofNat 64 320 = 320#64 from rfl, ← BitVec.ofNat_add]
    exact reads _ (by have := i.isLt; omega)
  · intro off inside
    exact reads _ (by omega)
  · intro off inside
    exact writes _ (by omega)
  · exact fun n fit => data_read_of_region a _ call.dataValid (fun p h => ⟨(call.dataRead p h).1, (call.dataRead p h).2, .inr (.inr h)⟩) n 8 fit
  · exact fun n fit => data_write_of_region a _ call.dataValid (fun p h => ⟨(call.dataWrite p h).1, (call.dataWrite p h).2, .inr h⟩) n 8 fit

private theorem sbox_span {base : Val} (call : SboxInvocation base) :
    canonicalSpan (call.cpu.rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29) := by
  rw [call.pc]
  simpa only [sboxPC, Nat.add_zero] using (encrypt_round_targets_of_image call.image).sboxCode

attribute [local irreducible] executeSbox sboxEvents

set_option maxRecDepth 8192 in
theorem sbox_scheduled {base : Val} (call : SboxInvocation base) (env : call.Environment) :
    ∃ out, CtrScheduledRun base call.authority env 0 call.cpu (sboxEvents call.cpu) out ∧
      (sboxEvents call.cpu).length ≤ 88 + 321 * sboxOperations.length ∧ SboxCallResult call out ∧
      ∀ e ∈ sboxEvents call.cpu, CallAccess (sboxScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let s := call.cpu
  have apart := sbox_separation_of_regions s call.stackValid call.dataValid call.apart
  obtain ⟨native, bound⟩ := sbox_leaf_native_observed base call.proofAuthority s call.live call.pc apart
    (sbox_span call) call.link (sbox_permissions call) call.code (sbox_code_authority call)
  obtain ⟨value, stack, ret, r12, r13, r14, r15, live, others, frame⟩ :=
    sbox_leaf_effect s call.live apart (sbox_span call) call.link
  obtain ⟨mem, path, same, allowed⟩ := native.scheduled_borrowed env (sbox_proof_scoped call) (fun _ here => .inl here)
  have saved (i : Fin 6) : (executeSbox s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
    fin_cases i
    exacts [others _ (.inl rfl), others _ (.inr rfl), r12, r13, r14, r15]
  have platform : platformState (executeSbox s) = platformState s := native.keeps_platform
  have zero := sbox_leaf_zero s call.live apart (sbox_span call) call.link
  refine ⟨_, sbox_schedule_raw path, bound, ⟨zero, ret, stack, live, saved, platform, ?_, ?_⟩, allowed⟩
  · have readEq (i : Fin 8) : mem.readSize .q (laneAddress (s.regs.get .rdi) i) =
        (executeSbox s).mem.readSize .q (laneAddress (s.regs.get .rdi) i) := by
      rw [byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro j
      exact congrArg (fun b : BitVec 8 => some ((none : Option Arm64.Perm), b))
        (same _ (.inr (.inr (plane_region_byte _ call.dataValid i j))))
    change sboxLanes (fun i => mem.readSize .q (laneAddress (s.regs.get .rdi) i)) = _
    rw [funext readEq, value, sbox_lanes_substitute]
  · intro p owned off data
    exact (same p owned).trans (frame p off (caller_outside_delta _ call.dataValid p data))

def sboxSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := SboxInvocation
  Environment := SboxInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => sboxScope base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := SboxCallResult
  stepBound _ := 7792
  scheduled := fun {base} call env events out => CtrScheduledRun base call.authority env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base call.authority profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters [.rsp, .rdi] a.cpu b.cpu ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

namespace aes128_sbox

def requirements : Stateless.Requirements := sboxSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine sboxSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := sbox_scheduled call env
    exact ⟨out, _, ran, bound, result, fun e hit event selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _, _⟩ := sbox_scheduled a envA
    obtain ⟨outB, runB, _, _, _⟩ := sbox_scheduled b envB
    have equalTrace := sbox_leaf_public_trace same.1 a.live b.live
      (sbox_separation_of_regions a.cpu a.stackValid a.dataValid a.apart)
      (sbox_separation_of_regions b.cpu b.stackValid b.dataValid b.apart) (sbox_span a)
    rw [← equalTrace] at runB
    exact ⟨outA, outB, _, _, runA.costed profile, runB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end aes128_sbox
end Crypto.AES128CTR.X86_64
