import Proofs.X25519.X86WorkGrants

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loaded CodeAuthority Replay)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.X86_64 (byteView byteView_read byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords)

def workAddress (base : Val) (job : Work) : Val :=
  base + BitVec.ofNat 64 (routineOffset (workArguments job).routine)

def swapAddress (base : Val) : Val := base + BitVec.ofNat 64 (routineOffset .cswap)

structure WorkImages (base : Val) (authority : Authority) (s : Cpu) : Prop where
  top : loaded instructions base s
  topRights : CodeAuthority instructions base authority
  bodies : ∀ job : Work, loaded (WorkImage job) (workAddress base job) s
  bodyRights : ∀ job : Work, CodeAuthority (WorkImage job) (workAddress base job) authority
  swap : loaded Crypto.X25519Cswap.X86_64.instructions (swapAddress base) s
  swapRights : CodeAuthority Crypto.X25519Cswap.X86_64.instructions (swapAddress base) authority

structure WorkReady (base : Val) (authority : Authority) (s : Cpu) : Prop where
  images : WorkImages base authority s
  stack : StackGrants authority (s.regs.get .rsp)
  live : s.ms = none

theorem WorkReady.resume {base : Val} {authority : Authority} {s : Cpu} (ready : WorkReady base authority s)
    (i : Fin 24) : canonical (base + BitVec.ofNat 64 (callOffset i) + 5#64) = true := by
  have inside : ∀ i : Fin 24, callOffset i + 5 < byteLength instructions := by decide +kernel
  have byte := (ready.images.topRights.code (callOffset i + 5) (inside i)).1
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at byte
  exact byte

private theorem not_stack {authority : Authority} {s : Cpu} {base : Val} {bytes : List (Array UInt8)}
    (stack : StackGrants authority (s.regs.get .rsp)) (rights : CodeAuthority bytes base authority)
    (j : Nat) (atCode : j < byteLength bytes) :
    ¬ (callStackArea (s.regs.get .rsp)).Contains (base + BitVec.ofNat 64 j) := by
  intro overlap
  exact rights.separate _ (rights.code j atCode).2 (stack.both _ overlap).2.2

theorem outside_stack_fields {authority : Authority} {sp p : Val}
    (stack : StackGrants authority sp) (outside : ¬ (callStackArea sp).Contains p) :
    (∀ slot : Slot, 32 ≤ (p - (sp + BitVec.ofNat 64 slot.offset)).toNat) ∧
    80 ≤ (p - (sp - 80#64)).toNat := by
  have sliceOutside (i n : Nat) (fits : i + n ≤ 592) :
      n ≤ (p - (callStackArea sp).base - BitVec.ofNat 64 i).toNat := by
    have fits' : i + n ≤ (callStackArea sp).bytes := fits
    have notOn : ¬ (regionSlice (callStackArea sp) i n).Contains p := by
      intro hit
      exact outside (regionSlice_inside _ _ _ stack.valid fits' _ hit)
    have separate := caller_outside_delta _ (regionSlice_valid _ _ _ stack.valid fits') p notOn
    change n ≤ (p - ((callStackArea sp).base + BitVec.ofNat 64 i)).toNat at separate
    rwa [← BitVec.sub_sub] at separate
  refine ⟨?_, ?_⟩
  · intro slot
    have bounded : slot.offset ≤ 480 := by cases slot <;> decide
    have result := sliceOutside (80 + slot.offset) 32 (by omega)
    rw [BitVec.sub_sub, BitVec.ofNat_add, ← BitVec.add_assoc, show (callStackArea sp).base = sp - 80#64 from rfl,
      BitVec.sub_add_cancel] at result
    exact result
  · have result := sliceOutside 0 80 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] using result

private theorem lift_code {authority : Authority} {s out : Cpu} {base : Val} {bytes : List (Array UInt8)}
    (stack : StackGrants authority (s.regs.get .rsp)) (rights : CodeAuthority bytes base authority)
    (code : loaded bytes base s)
    (cells : ∀ p, ¬ (callStackArea (s.regs.get .rsp)).Contains p →
      (byteView out.mem).cells p = (byteView s.mem).cells p) : loaded bytes base out := by
  intro j fit
  have same := read8_of_cell _ (cells _ (not_stack stack rights j fit))
  rw [byteView_read, byteView_read] at same
  exact (congrArg UInt8.ofBitVec same).trans (code j fit)

theorem WorkResult.ready {base : Val} {authority : Authority} {i : Fin 24} {job : Work} {s out : Cpu}
    (run : WorkResult base i job s out) (ready : WorkReady base authority s) :
    WorkReady base authority out := by
  have stable (p) (outside : ¬ (callStackArea (s.regs.get .rsp)).Contains p) := by
    obtain ⟨fields, scratch⟩ := outside_stack_fields ready.stack outside
    exact run.cells p (fields job.target) scratch
  have lifted {address : Val} {bytes : List (Array UInt8)} (code : loaded bytes address s)
      (rights : CodeAuthority bytes address authority) :
      loaded bytes address out := lift_code ready.stack rights code stable
  refine ⟨⟨lifted ready.images.top ready.images.topRights, ready.images.topRights,
    fun job => lifted (ready.images.bodies job) (ready.images.bodyRights job), ready.images.bodyRights,
    lifted ready.images.swap ready.images.swapRights, ready.images.swapRights⟩, ?_, run.live⟩
  rw [run.sp]
  exact ready.stack

def executeWork (i : Fin 24) (job : Work) (s : Cpu) : Cpu := execute (WorkProgram job) (called i s)

def WorkReplay (base : Val) (authority : Authority) (job : Work) (s : Cpu)
    (events : List Crypto.X86_64.Event) (out : Cpu) : Prop :=
  match job with
  | .add .. => Crypto.Ed25519.Add.X86_64.Replay (WorkImage job) (workAddress base job) authority
      s (WorkProgram job) events out
  | .sub .. => Crypto.X25519.Add.X86_64.Replay (WorkImage job) (workAddress base job) authority
      s (WorkProgram job) events out
  | .scale .. | .mul .. => Replay (WorkImage job) (workAddress base job) authority s (WorkProgram job) events out

theorem called_code {base imageBase : Val} {authority : Authority} {s : Cpu} {i : Fin 24}
    {bytes : List (Array UInt8)} (ready : StackGrants authority (s.regs.get .rsp))
    (effect : CallEffect base i s) (code : loaded bytes imageBase s)
    (rights : CodeAuthority bytes imageBase authority) : loaded bytes imageBase (called i s) := by
  intro k hk
  have not := not_stack ready rights k hk
  have stable : ((called i s).mem.read (imageBase + BitVec.ofNat 64 k)) =
      s.mem.read (imageBase + BitVec.ofNat 64 k) := by
    let p := imageBase + BitVec.ofNat 64 k
    have stack := (outside_stack_fields ready not).2
    have link := callOutside (s.regs.get .rsp) p stack
    rw [effect.memory]
    change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) _).read p = s.mem.read p
    rw [← byteView_read, ← byteView_read, byteView_write64]
    have cells := writeWords_outside (byteView s.mem) (s.regs.get .rsp - 8#64)
      (fun _ => base + BitVec.ofNat 64 (callOffset i) + 5#64) 1 p link
    exact read8_of_cell _ (by simpa [writeWords] using cells)
  exact (congrArg UInt8.ofBitVec stable).trans (code k hk)

theorem invoke_work {base : Val} {authority : Authority} {s : Cpu} (i : Fin 24) (job : Work)
    (plan : argumentsAt i = workArguments job) (pc : s.rip = base + BitVec.ofNat 64 (prepareOffset i))
    (ready : WorkReady base authority s) :
    let out := executeWork i job s
    WorkResult base i job s out ∧ ∃ events, WorkReplay base authority job (called i s) events out := by
  have target : calleeAddress base i = workAddress base job := by rw [calleeAddress, workAddress, plan]
  have code := ready.images.bodies job
  have rights := ready.images.bodyRights job
  have canonicalTarget : canonical (calleeAddress base i) = true := by
    rw [target]
    have existsByte : 0 < byteLength (WorkImage job) := by
      cases job
      · change 0 < byteLength Crypto.Ed25519.Add.X86_64.instructions; decide +kernel
      · change 0 < byteLength Crypto.Ed25519.Sub.X86_64.instructions; decide +kernel
      · change 0 < byteLength Crypto.X25519.Mul.Standard.X86_64.instructions; decide +kernel
      · change 0 < byteLength Crypto.X25519.MulA24.X86_64.instructions; decide +kernel
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (rights.code 0 existsByte).1
  have effect := call_effect i ready.live pc canonicalTarget
  have coded : loaded (WorkImage job) (calleeAddress base i) (called i s) :=
    target.symm ▸ called_code ready.stack effect code rights
  have native := effect.nativePC.trans target
  cases job with
  | add dst left right =>
    have result := work_add effect plan (ready.resume i)
    have access := ready.stack.add effect plan (target.symm ▸ rights)
    exact ⟨result, Crypto.Ed25519.Add.X86_64.path native (target ▸ coded) effect.live (target ▸ access) rights.separate⟩
  | sub dst left right =>
    have result := work_sub effect plan (ready.resume i)
    have access := ready.stack.sub effect plan (target.symm ▸ rights)
    exact ⟨result, Crypto.Ed25519.Sub.X86_64.path native (target ▸ coded) effect.live (target ▸ access) rights.separate⟩
  | scale dst input =>
    have result := work_scale effect plan (ready.resume i)
    have access := ready.stack.scale effect plan (target.symm ▸ rights)
    exact ⟨result, Crypto.X25519.MulA24.X86_64.native_trace _ native (target ▸ coded) effect.live
      (target ▸ access) rights.separate⟩
  | mul dst left right =>
    obtain ⟨result, trace⟩ := work_multiply effect plan (ready.resume i) coded (target.symm ▸ rights)
      (ready.stack.multiply effect plan)
    refine ⟨result, ?_⟩
    change ∃ events, Replay Crypto.X25519.Mul.Standard.X86_64.instructions
      (workAddress base (.mul dst left right)) authority (called i s) Crypto.X25519.Mul.Standard.X86_64.program events _
    rw [← target]
    exact trace

theorem invoke_swap_checked {base : Val} {authority : Authority} {s : Cpu}
    (i : Fin 24) (left right : Slot) (swaps : Bool)
    (plan : argumentsAt i = ⟨.cswap, [left, right], true⟩) (apart : left ≠ right)
    (pc : s.rip = base + BitVec.ofNat 64 (prepareOffset i))
    (ready : WorkReady base authority s) (mask : s.regs.get .rbx = Crypto.X25519Cswap.maskWord swaps) :
    let out := execute Crypto.X25519Cswap.X86_64.code (called i s)
    SwapCall base i left right swaps s out ∧ ∃ events,
      Replay Crypto.X25519Cswap.X86_64.instructions (swapAddress base) authority (called i s)
        Crypto.X25519Cswap.X86_64.code events out := by
  have target : calleeAddress base i = swapAddress base := by rw [calleeAddress, plan]; rfl
  have canonical : canonical (calleeAddress base i) = true := by
    rw [target]
    have size : 0 < byteLength Crypto.X25519Cswap.X86_64.instructions := by decide +kernel
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (ready.images.swapRights.code 0 size).1
  have effect := call_effect i ready.live pc canonical
  have code := called_code ready.stack effect ready.images.swap ready.images.swapRights
  obtain ⟨run, linked⟩ := invoke_swap effect apart plan mask (ready.resume i) (target.symm ▸ code)
    (target.symm ▸ ready.images.swapRights) (ready.stack.swap effect plan apart)
  exact ⟨run, target ▸ linked⟩

theorem SwapCall.ready {base : Val} {authority : Authority} {i : Fin 24} {left right : Slot} {swaps : Bool}
    {s out : Cpu} (run : SwapCall base i left right swaps s out) (ready : WorkReady base authority s) :
    WorkReady base authority out := by
  have stable (p) (outside : ¬ (callStackArea (s.regs.get .rsp)).Contains p) := by
    obtain ⟨fields, scratch⟩ := outside_stack_fields ready.stack outside
    exact run.cells p fields scratch
  have lifted {address : Val} {bytes : List (Array UInt8)} (code : loaded bytes address s)
      (rights : CodeAuthority bytes address authority) :
      loaded bytes address out := lift_code ready.stack rights code stable
  refine ⟨⟨lifted ready.images.top ready.images.topRights, ready.images.topRights,
    fun job => lifted (ready.images.bodies job) (ready.images.bodyRights job), ready.images.bodyRights,
    lifted ready.images.swap ready.images.swapRights, ready.images.swapRights⟩, ?_, run.live⟩
  rw [run.sp]
  exact ready.stack

end Crypto.X25519.Ladder.X86_64
