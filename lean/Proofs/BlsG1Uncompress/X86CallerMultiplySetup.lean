import Proofs.BlsG1Uncompress.X86CallerMultiply

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def CallerProduct.standard : CallerProduct → StandardMultiplySite
  | .square => .square
  | .cube => .cube

def CallerProduct.adx : CallerProduct → ADXMultiplySite
  | .square => .square
  | .cube => .cube

def CallerProduct.args (site : CallerProduct) := site.adx.args

def CallerProduct.call (fast : Bool) (site : CallerProduct) :=
  if fast then site.adx.call else site.standard.call

def CallerProduct.callOffset (site : CallerProduct) := site.adx.offset

def CallerProduct.entry (fast : Bool) (site : CallerProduct) (s : Cpu) :=
  step (site.call fast) (execute site.args s)

private theorem product_prepared (site : CallerProduct) (s : Cpu) (live : s.ms = none) :
    ProductPrepared s (execute site.args s) site.adx.leftOffset 0 site.adx.outputOffset site.adx.argsLength :=
  adx_multiply_arguments_prepared s site.adx live

private theorem product_entered (fast : Bool) (site : CallerProduct) {base : Val} (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (target : canonical (CallerProduct.target fast base) = true) :
    MultiplyEntered s (site.entry fast s) (CallerProduct.target fast base)
      (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out) := by
  cases fast <;> cases site
  · exact standard_square_entry s pc live target
  · exact standard_cube_entry s pc live target
  · exact adx_square_entry s pc live target
  · exact adx_cube_entry s pc live target

private theorem product_args_same (site : CallerProduct) {a b : Cpu}
    (liveA : a.ms = none) (liveB : b.ms = none) (same : a.rip = b.rip) :
    observations site.args a = observations site.args b := by
  cases site <;>
    simp (config := {decide := true}) [CallerProduct.args, CallerProduct.adx, ADXMultiplySite.args,
      standardSquareArgs, standardCubeArgs, observations, leaWord, fromReg,
      Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      step, Cpu.stopped, liveA, liveB, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
      Cpu.getReg, Regs.get_set_ne, same]

private theorem product_args_grants (site : CallerProduct) (s : Cpu) (rights : Authority) :
    DataGrants rights site.args s := by
  cases site <;>
    simp (config := {decide := true}) [CallerProduct.args, CallerProduct.adx, ADXMultiplySite.args,
      standardSquareArgs, standardCubeArgs, DataGrants, leaWord, fromReg,
      Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

private theorem product_args_checked (fast : Bool) (site : CallerProduct) :
    checkFragmentIn (profileWrapperBytes fast) site.offset site.args = true := by
  cases fast <;> cases site <;> decide +kernel

private theorem product_call_linked (fast : Bool) (site : CallerProduct) {base : Val} {rights : Authority}
    (s : Cpu) (pc : s.rip = base + BitVec.ofNat 64 site.callOffset)
    (image : loaded (profileWrapperBytes fast) base s) (live : s.ms = none)
    (grants : PermittedAccesses rights s (site.call fast) [⟨true, s.regs.get .rsp - 8#64, 8⟩]) :
    LinkedReplay (profileWrapperFamily fast base) rights s
      [(s.rip, site.call fast, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] (step (site.call fast) s) := by
  cases fast
  · have atCall : s.rip = base + BitVec.ofNat 64 site.standard.offset := by
      convert pc using 3 <;> cases site <;> rfl
    exact standard_multiply_call_linked s site.standard atCall image live grants
  · exact adx_multiply_call_linked s site.adx pc image live grants

private theorem product_target_canonical {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) : canonical (CallerProduct.target fast base) = true := by
  cases fast
  · have code := caller_code_authority resources (parserProductImage false)
    have nonempty : 0 < Crypto.Keccak256.byteLength Crypto.BlsFpMul.Standard.x86Instructions := by decide +kernel
    have atEntry := (code.code 0 nonempty).1
    change canonical (Crypto.BlsFpFromBytes.StandardX86_64.multiplyBase (standardParseAt base) + 0#64) = true
      at atEntry
    simpa only [standard_parser_multiply_image, BitVec.add_zero] using atEntry
  · have code := caller_code_authority resources (parserProductImage true)
    have nonempty : 0 < Crypto.Keccak256.byteLength Crypto.BlsFpMul.Standard.x86ADXInstructions := by decide +kernel
    have atEntry := (code.code 0 nonempty).1
    change canonical (Crypto.BlsFpFromBytes.StandardADXX86_64.multiplyBase (adxParseAt base) + 0#64) = true
      at atEntry
    rw [show Crypto.BlsFpFromBytes.StandardADXX86_64.multiplyBase (adxParseAt base) = adxMultiplyAt base
      from adx_parser_multiply_image base, BitVec.add_zero] at atEntry
    exact atEntry

theorem caller_product_setup {fast : Bool} {base : Val} {rightsA rightsB : Authority}
    {a b s t : Cpu} {priorEvents} (site : CallerProduct)
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (pathA : LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a priorEvents s)
    (pathB : LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b priorEvents t)
    (pcA : s.rip = base + BitVec.ofNat 64 site.offset) (pcB : t.rip = base + BitVec.ofNat 64 site.offset)
    (liveA : s.ms = none) (liveB : t.ms = none)
    (stackA : s.regs.get .rsp = a.regs.get .rsp - 264#64)
    (stackB : t.regs.get .rsp = b.regs.get .rsp - 264#64)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ events,
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events (site.entry fast s) ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events (site.entry fast t) ∧
      MultiplyEntered s (site.entry fast s) (CallerProduct.target fast base)
        (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out) ∧
      MultiplyEntered t (site.entry fast t) (CallerProduct.target fast base)
        (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out) ∧ events.length ≤ priorEvents.length + 100 := by
  let u := execute site.args s
  let v := execute site.args t
  have setupA : ProductPrepared s u _ _ _ _ := product_prepared site s liveA
  have setupB : ProductPrepared t v _ _ _ _ := product_prepared site t liveB
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  have imageS := pathA.keeps_code ⟨codeA.code, codeA.separate⟩ imageA
  have imageT := pathB.keeps_code ⟨codeB.code, codeB.separate⟩ imageB
  obtain ⟨eventsA, argsA⟩ := wrapper_replay_image (product_args_checked fast site) pcA imageS codeA
    (product_args_grants site s _) setupA.live
  obtain ⟨eventsB, argsB⟩ := wrapper_replay_image (product_args_checked fast site) pcB imageT codeB
    (product_args_grants site t _) setupB.live
  have same : eventsA = eventsB := by
    rw [replay_observes argsA, replay_observes argsB, product_args_same site liveA liveB (pcA.trans pcB.symm)]
  have atA : u.rip = base + BitVec.ofNat 64 site.callOffset := by
    rw [setupA.pc, pcA, BitVec.add_assoc]
    cases site <;> rfl
  have atB : v.rip = base + BitVec.ofNat 64 site.callOffset := by
    rw [setupB.pc, pcB, BitVec.add_assoc]
    cases site <;> rfl
  have frameA : u.regs.get .rsp = a.regs.get .rsp - 264#64 := setupA.stack.trans stackA
  have frameB : v.regs.get .rsp = b.regs.get .rsp - 264#64 := setupB.stack.trans stackB
  have frames : u.regs.get .rsp = v.regs.get .rsp := by rw [frameA, frameB, sameStack]
  have grant {r : Authority} {caller ready : Cpu} (res : CallerResources fast base r caller)
      (pc : ready.rip = base + BitVec.ofNat 64 site.callOffset)
      (stack : ready.regs.get .rsp = caller.regs.get .rsp - 264#64) :
      PermittedAccesses (callerAuthority fast base caller r) ready (site.call fast)
        [⟨true, ready.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨caller_wrapper_fetch res _ _ pc (by cases fast <;> cases site <;> decide +kernel), ?_⟩
    intro access member p hit
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨j, fits, rfl⟩ := hit
    have address : ready.regs.get .rsp - 8#64 = caller.regs.get .rsp - 272#64 := by rw [stack]; bv_omega
    change canonical (ready.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ _
    simp only [address]
    exact caller_write res _ (caller_parser_slot res j fits)
  have imageU : loaded (profileWrapperBytes fast) base u := by
    simpa only [loaded, setupA.memory] using imageS
  have imageV : loaded (profileWrapperBytes fast) base v := by
    simpa only [loaded, setupB.memory] using imageT
  have callA := product_call_linked fast site u atA imageU setupA.live (grant left atA frameA)
  have callB := product_call_linked fast site v atB imageV setupB.live (grant right atB frameB)
  rw [← frames, ← (atA.trans atB.symm)] at callB
  have target := product_target_canonical left
  exact ⟨_,
    (pathA.append (wrapper_in_complete (profile_wrapper_linked argsA))).append (wrapper_in_complete callA),
    (pathB.append (wrapper_in_complete (profile_wrapper_linked (same.symm ▸ argsB)))).append (wrapper_in_complete callB),
    product_entered fast site s pcA liveA target, product_entered fast site t pcB liveB target, by
      simp only [List.length_append, List.length_singleton, replay_observes argsA, wrapper_observations_length]
      have count : site.args.length + 1 ≤ 100 := by cases site <;> decide +kernel
      omega⟩

end Crypto.BlsG1Uncompress.X86_64

