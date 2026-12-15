import Proofs.Secp256k1LiftX.X86FieldStep
import Proofs.Secp256k1LiftX.X86ThroughPower

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64 (DataByte Event read64_write64)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded decodeAt)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)

open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 17000
set_option maxHeartbeats 6000000

theorem linked_call {base : Val} {s : Cpu} {a : Authority} {off : Nat} {disp : Val}
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (bounded : off + 5 ≤ byteLength image) (fits : off < 2 ^ 64)
    (decoded : decodeAt decodeChunk image off = some ⟨.call (.rel disp), 5⟩)
    (code : loaded image base s) (access : CodeAuthority image base a)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (family base) a s
      [(s.rip, ⟨.call (.rel disp), 5⟩, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
      (step ⟨.call (.rel disp), 5⟩ s) := by
  have rights : PermittedAccesses a s ⟨.call (.rel disp), 5⟩ [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, inside, rfl⟩
      change i < 5 at inside
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact access.code _ (by omega)
    · intro act observed p touched
      obtain rfl := List.mem_singleton.mp observed
      exact slot p touched
  exact LinkedReplay.step (family := family base) (r := Image.parent) live
    (fetch_loaded code pc fits decoded) (.call _) rfl rights (.nil _)

private theorem classify : ∀ i : CallIndex, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  decide +kernel

private theorem checked : ∀ i : CallIndex,
    checkPath (argumentOffset i) (callArguments i) = true ∧
    branchOffset i + 5 ≤ byteLength image ∧ branchOffset i < 2 ^ 64 ∧
    decodeAt decodeChunk image (branchOffset i) = some (callInstruction i) := by decide +kernel

private theorem ready (a : Authority) (s : Cpu) (i : CallIndex) :
    Crypto.Poly1305.X86_64.DataGrants a (callArguments i) s := by
  rcases classify i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

def entryTrace (i : CallIndex) (s : Cpu) :=
  let args := execute (callArguments i) s
  parentTrace (callArguments i) s ++
    [(args.rip,callInstruction i,[⟨true,args.regs.get .rsp - 8#64,8⟩])]

theorem Invocation.enter_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace} (i : CallIndex)
    (path : LinkedReplay (family base) a s trace u)
    (reg : Registers base s u)
    (site : u.rip = base + BitVec.ofNat 64 (argumentOffset i)) :
    LinkedReplay (family base) a u (entryTrace i u) (entered i u) ∧ EnteredCall i base u (entered i u) := by
  have entry := enter_call_effect i base u reg.live site (c.callTarget i)
  refine ⟨?_,entry⟩
  let args := execute (callArguments i) u
  have prep := prepare_arguments i u reg.live
  have readyPC : args.rip = base + BitVec.ofNat 64 (branchOffset i) := by
    rw [show args.rip = _ from prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have access := c.access .parent
  have code := path.keeps_code access (c.code .parent)
  obtain ⟨events,replay⟩ := path_replay (checked i).1 site code ⟨access.code,access.separate⟩ (ready a u i) prep.live
  have before := parent_linked replay
  have bytes := before.keeps_code access code
  have slot : ∀ p, DataByte ⟨true,args.regs.get .rsp - 8#64,8⟩ p → canonical p = true ∧ a.writable p := by
    have link : args.regs.get .rsp - 8#64 = (returnSlot s).base := by
      rw [prep.stack,← entry.stack,link_address reg entry]
    rw [link]
    have inside := regionSlice_inside (stackBuffer s) 208 8 c.stackRead.extent (by change 208 + 8 ≤ 464; decide)
    have valid : (returnSlot s).Valid :=
      regionSlice_valid _ _ _ c.stackRead.extent (by change 208 + 8 ≤ 464; decide)
    rintro _ ⟨j, bound, rfl⟩
    exact c.stackWrite.write _ (inside _ (Crypto.ARM64.Imported.caller_region_contains_offset _ valid j bound))
  have jumped := linked_call (disp := displacement i) readyPC prep.live (checked i).2.1
    (checked i).2.2.1 (checked i).2.2.2 bytes access slot
  rw [parent_trace replay] at before
  exact before.append jumped

end Crypto.Secp256k1.LiftX.X86_64
