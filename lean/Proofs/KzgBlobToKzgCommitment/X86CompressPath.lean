import Proofs.KzgBlobToKzgCommitment.X86Edges
import Proofs.KzgBlobToKzgCommitment.X86Arguments
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Kzg.FrPow.X86_64 (region_data)
variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat} {c : Invocation rom profile base s size}

def compressTrace (base sp : Val) : Trace := [(base + 147#64,⟨.lea .q .rdi {base := some .r14,disp := 131072},7⟩,[]),
   (base + 154#64,⟨.lea .q .rsi {base := some .r13},4⟩,[]),(base + 158#64,compressCall,[⟨true,sp - 8#64,8⟩])]

theorem compress_trace (pc : u.rip = base + 147#64) (live : u.ms = none) :
    observations (prepareCompress ++ [compressCall]) u = compressTrace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_compress_effect u live]
  have site : (compressReady u).rip = base + 158#64 := by
    change u.rip + 11#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have after : observations [compressCall] (compressReady u) =
      [(base + 158#64,compressCall,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    change [((compressReady u).rip,compressCall,[DataAccess.mk true ((compressReady u).regs.get .rsp - 8#64) 8])] = _
    rw [site]
    simp (config := {decide := true}) [compressReady,Regs.get_set_ne]
  rw [after,prepareCompress,compressTrace]
  simp only [observations,Crypto.HMACSHA256.X86_64.rangeEvents]
  rw [Crypto.Kzg.Challenge.X86_64.lea_q _ _ _ _ _ live]
  simp only [pc,BitVec.add_assoc]
  rfl

theorem compress_path (h : Intact c u) (pc : u.rip = base + 147#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (endLive : (execute (prepareCompress ++ [compressCall]) u).ms = none) :
    LinkedReplay (family profile base) c.authority u (compressTrace base (u.regs.get .rsp))
      (execute (prepareCompress ++ [compressCall]) u) := by
  rw [← compress_trace pc live]
  refine fragment_replay (compress_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [compress_trace pc live,compressTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [sp]
    exact c.push_grant

#print axioms compress_path
end Crypto.Kzg.BlobToKzgCommitment.X86_64
