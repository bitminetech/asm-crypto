import Proofs.X25519Invert.X86PublicBoundary
import Proofs.X25519Invert.X86Native
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BorrowedState
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.X25519.Invert.X86_64

set_option maxRecDepth 16384

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess savedReg platformState byteView)
open Crypto.X25519.Mul.Standard.X86_64 (publicEvents)
open Crypto.HMACSHA256 (BorrowedNative stackRegion)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority returnCode)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def codeRegion (base : Val) : Region := ⟨base, 221⟩
def mulRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 multiplyOffset, 545⟩
def tableRegion (base : Val) : Region := ⟨exponentAddress base, 32⟩

def callScope (base : Val) (s : Cpu) : BorrowScope where
  shared p :=
    (codeRegion base).Contains p ∨ (mulRegion base).Contains p ∨ (tableRegion base).Contains p ∨
      (returnSlot s).Contains p ∨ (inputRegion s).Contains p
  exclusive p := (fullStack s).Contains p ∨ (resultRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : CodeState base cpu
  codeExtent : (codeRegion base).Valid
  mulExtent : (mulRegion base).Valid
  tableExtent : (tableRegion base).Valid
  regions : EntryRegions authority cpu
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  mulAccess : ∀ p, (mulRegion base).Contains p → canonical p = true ∧ authority.executable p
  tableRead : ∀ p, (tableRegion base).Contains p → canonical p = true ∧ authority.readable p
  separatesCode : ∀ p, (callScope base cpu).exclusive p →
    ¬((codeRegion base).Contains p ∨ (mulRegion base).Contains p ∨ (tableRegion base).Contains p)

private def Invocation.clippedAuthority {base : Val} (call : Invocation base) : Authority :=
  let scope := callScope base call.cpu
  ⟨fun p => call.authority.readable p ∧ scope.protected p,
   fun p => call.authority.writable p ∧ scope.exclusive p,
   fun p => call.authority.executable p ∧ ((codeRegion base).Contains p ∨ (mulRegion base).Contains p)⟩

private def Invocation.clippedRegions {base : Val} (call : Invocation base) :
    EntryRegions call.clippedAuthority call.cpu := by
  refine { call.regions with
    stackRead := ?_, stackWrite := ?_, linkRead := ?_, inputRead := ?_, outputWrite := ?_ }
  · intro p hp
    obtain ⟨canonical, read⟩ := call.regions.stackRead p hp
    exact ⟨canonical, read, .inr (.inl hp)⟩
  · intro p hp
    obtain ⟨canonical, write⟩ := call.regions.stackWrite p hp
    exact ⟨canonical, write, .inl hp⟩
  · intro p hp
    obtain ⟨canonical, read⟩ := call.regions.linkRead p hp
    exact ⟨canonical, read, .inl (.inr (.inr (.inr (.inl hp))))⟩
  · intro p hp
    obtain ⟨canonical, read⟩ := call.regions.inputRead p hp
    exact ⟨canonical, read, .inl (.inr (.inr (.inr (.inr hp))))⟩
  · intro p hp
    obtain ⟨canonical, write⟩ := call.regions.outputWrite p hp
    exact ⟨canonical, write, .inr hp⟩

private theorem Invocation.clippedRights {base : Val} (call : Invocation base) :
    ScopedAuthority (callScope base call.cpu) call.clippedAuthority := by
  refine ⟨fun _ h => h.2, fun _ h => h.2, ?_⟩
  intro p hp
  exact .inl (hp.2.elim Or.inl (fun h => .inr (.inl h)))

private theorem Invocation.code_rights {base : Val} (call : Invocation base) : CodeRights base call.clippedAuthority := by
  have caller : byteLength instructions = 221 := by decide +kernel
  have callee : byteLength mulInstructions = 545 := by decide +kernel
  have readOnly (p : Val) (ex : call.clippedAuthority.executable p) (wr : call.clippedAuthority.writable p) : False :=
    call.separatesCode p wr.2 (ex.2.elim Or.inl (fun h => .inr (.inl h)))
  refine ⟨⟨?_, readOnly⟩, ⟨?_, readOnly⟩⟩
  · intro i hi
    have inside := caller_region_contains_offset _ call.codeExtent i (by rwa [caller] at hi)
    exact ⟨(call.codeAccess _ inside).1, (call.codeAccess _ inside).2, .inl inside⟩
  · intro i hi
    have inside := caller_region_contains_offset _ call.mulExtent i (by rwa [callee] at hi)
    exact ⟨(call.mulAccess _ inside).1, (call.mulAccess _ inside).2, .inr inside⟩

private theorem Invocation.table_rights {base : Val} (call : Invocation base) : TableRights base call.clippedAuthority := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact (call.tableRead _ (caller_region_contains_offset _ call.tableExtent i hi)).1
  · intro i hi
    have inside := caller_region_contains_offset _ call.tableExtent i hi
    exact ⟨(call.tableRead _ inside).2, .inl (.inr (.inr (.inl inside)))⟩
  · intro i hi wr
    exact call.separatesCode _ wr.2 (.inr (.inr (caller_region_contains_offset _ call.tableExtent i hi)))

private theorem Invocation.return_read_only {base : Val} (call : Invocation base) (p : Val)
    (inLink : (returnSlot call.cpu).Contains p) : ¬call.clippedAuthority.writable p := by
  intro write
  rcases call.clippedRights.write p write with inFrame | inResult
  · change (call.cpu.regs.get .rsp).toNat ≤ p.toNat ∧ _ at inLink
    change _ ∧ p.toNat < ((call.cpu.regs.get .rsp - 200#64).toNat + 200) at inFrame
    have low := call.regions.available
    have spLimit := (call.cpu.regs.get .rsp).isLt
    have baseNat : (call.cpu.regs.get .rsp - 200#64).toNat = (call.cpu.regs.get .rsp).toNat - 200 := by
      rw [BitVec.toNat_sub]
      change (2^64 - 200 + (call.cpu.regs.get .rsp).toNat) % 2^64 = _
      have rearrange : 2^64 - 200 + (call.cpu.regs.get .rsp).toNat =
          ((call.cpu.regs.get .rsp).toNat - 200) + 2^64 := by omega
      rw [rearrange, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact call.regions.resultSeparateLink p ⟨inResult, inLink⟩

def Invocation.Env {base : Val} (call : Invocation base) := Environment (callScope base call.cpu)

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop extends NativeResult call.cpu out where
  fieldValue : Crypto.X25519.Mul.Standard.fieldValue (outputWords call.cpu out).bytes = reference (inputWords call.cpu).bytes
  outside : ∀ p, (callScope base call.cpu).protected p → ¬(fullStack call.cpu).Contains p →
    ¬(resultRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p

private theorem observed_count (prog : List Instr) (s : Cpu) : (publicEvents prog s).length = prog.length := by
  induction prog generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [publicEvents, List.length_cons, ih]

private theorem product_count (site : CallSite) (s : Cpu) : (site.events s).length ≤ 160 := by
  unfold CallSite.events
  simp only [List.length_append, List.length_cons, observed_count]
  cases site <;> decide +kernel

private theorem round_count (s : Cpu) (i : Fin 255) : (roundEvents s i).length ≤ 336 := by
  unfold roundEvents afterProductsEvents afterSquareEvents
  cases bit : exponent.testBit i.val <;>
    simp only [bit, Bool.false_eq_true, if_false, if_true, List.length_append, List.length_nil,
      observed_count] <;> have a := product_count CallSite.square s <;>
    have b := product_count CallSite.multiply (afterSquare s) <;>
    have table : tableCode.length = 8 := by decide +kernel
  all_goals have latch : latchCode.length = 2 := by decide +kernel
  all_goals have retain : retainSquare.length = 8 := by decide +kernel
  all_goals simp only [table, latch, retain, List.length_singleton] <;> omega

private theorem loop_count (n : Nat) (fits : n < 255) (s : Cpu) :
    (loopEvents n fits s).length ≤ 336 * (n + 1) := by
  induction n generalizing s with
  | zero => exact round_count s ⟨0, fits⟩
  | succ n ih =>
    rw [loopEvents, List.length_append]
    have one := round_count s ⟨n + 1, fits⟩
    have rest := ih (by omega) (runRound s ⟨n + 1, fits⟩)
    omega

private theorem full_count (s : Cpu) : (boundaryEvents s).length ≤ 87000 := by
  have loop := loop_count 254 (by decide) (entryHead s)
  have prologue : (callerEnter 72#64 4).length = 7 := by decide +kernel
  have prep : entryBody.length = 7 := by decide +kernel
  have finish : finishBody.length = 8 := by decide +kernel
  have epilogue : (returnCode 72#64 4).length = 8 := by decide +kernel
  unfold boundaryEvents entryEvents
  simp only [List.length_append, observed_count, prologue, prep, finish, epilogue]
  omega

private theorem transfer_result {base : Val} (call : Invocation base) {serial : Cpu} {memory : Mem}
    {events : List Event} (path : LinkedReplay base call.clippedAuthority call.cpu events serial)
    (native : NativeResult call.cpu serial)
    (kept : KeepsBorrowed (callScope base call.cpu) serial.mem.read memory.read) :
    Result call {serial with mem := memory} := by
  let out : Cpu := {serial with mem := memory}
  have same : outputWords call.cpu out = outputWords call.cpu serial := by
    unfold outputWords
    rw [words_as_read, words_as_read]
    apply ARM64.readWords_of_cells
    intro i hi
    let p := call.cpu.regs.get .rsi + BitVec.ofNat 64 i
    have inResult : (resultRegion call.cpu).Contains p := caller_region_contains_offset _ call.regions.resultValid i hi
    have h : memory.read p = serial.mem.read p := kept p (Or.inr (Or.inr inResult))
    change (byteView memory).cells p = (byteView serial.mem).cells p
    simp only [byteView, Arm64.Memory.ofFn, h]
  have value : EthLib.Base.ByteOrder.ofLE (outputWords call.cpu out).bytes = representative (inputWords call.cpu).bytes :=
    same.symm ▸ native.value
  refine ⟨⟨value, native.success, native.pc, native.stack, native.saved, native.platform, native.live⟩, ?_, ?_⟩
  · apply (representsInverse_iff_fieldValue _ _).mp
    change EthLib.Base.ByteOrder.ofLE (outputWords call.cpu out).bytes % Crypto.X25519.Add.modulus = _
    rw [value, representative_mod]
  · intro p held outsideStack outsideResult
    have readOnly : ¬call.clippedAuthority.writable p := fun wr =>
      (call.clippedRights.write p wr).elim outsideStack outsideResult
    exact (kept p held).trans (path.keeps_unwritable p readOnly)

private theorem schedule_weaken {base : Val} {scope : BorrowScope} {env : Environment scope}
    {inner outer : Authority} (grants : Crypto.BlsFp6Mul.X86_64.Subset inner outer)
    {tick : Nat} {s out : Cpu} {events : List Event}
    (path : LinkedSchedule base inner env tick s events out) : LinkedSchedule base outer env tick s events out := by
  induction path with
  | nil => exact .nil _ _
  | step live fetch form observed permitted _ ih =>
    exact .step live fetch form observed (Crypto.BlsFp6Mul.X86_64.permits_weaken grants permitted) ih

attribute [local irreducible] boundary

set_option maxRecDepth 8192 in
private theorem execute_call {base : Val} (call : Invocation base) (env : call.Env) :
    ∃ out, LinkedSchedule base call.authority env 0 call.cpu (boundaryEvents call.cpu) out ∧ Result call out ∧
      ∀ e ∈ boundaryEvents call.cpu, CallAccess (callScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨path, native⟩ := native_inverts call.cpu call.pc call.live call.code call.code_rights call.table_rights
    call.clippedRegions call.returnCanonical call.return_read_only
  have ourCode : byteLength instructions = 221 := by decide +kernel
  have mulCode : byteLength mulInstructions = 545 := by decide +kernel
  have mainHeld (i : Nat) (hi : i < byteLength instructions) :
      (callScope base call.cpu).protected (base + BitVec.ofNat 64 i) :=
    Or.inl (Or.inl (caller_region_contains_offset _ call.codeExtent i (by rwa [ourCode] at hi)))
  have mulHeld (i : Nat) (hi : i < byteLength mulInstructions) :
      (callScope base call.cpu).protected (base + BitVec.ofNat 64 multiplyOffset + BitVec.ofNat 64 i) :=
    Or.inl (Or.inr (Or.inl (caller_region_contains_offset _ call.mulExtent i (by rwa [mulCode] at hi))))
  obtain ⟨memory, runs, kept⟩ := path.scheduled env call.clippedRights mainHeld mulHeld 0 call.cpu.mem
    (KeepsBorrowed.refl _ _)
  let serial := boundary call.cpu
  let out := {serial with mem := memory}
  have atStart : ({call.cpu with mem := call.cpu.mem} : Cpu) = call.cpu := by cases call.cpu; rfl
  rw [atStart] at runs
  have subset : Crypto.BlsFp6Mul.X86_64.Subset call.clippedAuthority call.authority :=
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  exact ⟨out, schedule_weaken subset runs, transfer_result call path native kept, path.borrowed_accesses call.clippedRights⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Env
  Profile := fun _ => Event → Nat
  scope := fun {base} call => callScope base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 87000
  scheduled := fun {base} call env events out => LinkedSchedule base call.authority env 0 call.cpu events out
  costed := fun {base} call env weight events out cost =>
    LinkedSchedule base call.authority env 0 call.cpu events out ∧ cost = (events.map weight).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace x25519_invert

def requirements : BorrowedState.Requirements :=
  ⟨specification, fun out => out.regs.get .rax, fun _ => 0⟩

theorem equal : BorrowedState.Equal requirements := by
  refine ⟨specification.equal ?_ ?_ (fun _ _ => 1) ?_, fun _ _ r => r.success⟩
  · intro base call env
    obtain ⟨out, ran, result, allowed⟩ := execute_call call env
    refine ⟨out, boundaryEvents call.cpu, ran, full_count call.cpu, result, ?_⟩
    intro e he access inside
    obtain rfl := List.mem_singleton.mp inside
    exact allowed e he
  · intro base a b envA envB same weight
    obtain ⟨outA, runA, _, _⟩ := execute_call a envA
    obtain ⟨outB, runB, _, _⟩ := execute_call b envB
    rw [← boundary_public same a.live b.live a.code b.code a.code_rights b.code_rights a.table_rights b.table_rights
      a.clippedRegions b.clippedRegions a.pc b.pc] at runB
    exact ⟨outA, outB, boundaryEvents a.cpu, ((boundaryEvents a.cpu).map weight).sum, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base call env profile events out cost runs
    exact runs.1

end x25519_invert
end Crypto.X25519.Invert.X86_64
