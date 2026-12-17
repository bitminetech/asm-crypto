import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86EncoderCall
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.FrToBytes.X86_64
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)

namespace EncoderArgs.Sent

variable {a : Sent r entries tick x y v} {m : EncoderImage r}
    {k : Nat} (h : a.Run m k es z)
include h

theorem carried : Carried b (stack r.start) fixed y.cpu z.cpu := by
  constructor
  · intro p shared
    apply same_cell_of_read
    apply h.kept p (.inl shared)
    exact fun own => r.entry.regions.apart p shared ((a.admitted m).delegate.exclusive p own)

theorem saved : Same (byteView x.cpu.mem) (byteView z.cpu.mem) (spill r.start) := by
  apply a.held.spills.trans
  intro p hit
  have inside := r.entry.spill_inside p hit
  apply same_cell_of_read
  apply h.kept p (.inr (.inl inside))
  rintro (st|out)
  · exact a.launch.frame.separate 232 (by decide) p ⟨st,hit⟩
  · change (outputRegion y.cpu).Contains p at out
    rw [(a.admitted m).dest_area] at out
    exact r.entry.regions.stackOutput p ⟨inside,out⟩

theorem active : Active r z := by
  refine ⟨⟨a.incoming.carried.trans (carried h),h.result.live⟩,?_⟩
  change z.cpu.regs.get .rsp = r.start.regs.get .rsp - 72#64
  have sp : z.cpu.regs.get .rsp = y.cpu.regs.get .rsp + 8#64 := h.result.stack
  rw [sp,a.launch.frame.level]
  bv_omega

theorem platform : platformState z.cpu = platformState x.cpu := by
  exact h.result.platform.trans a.held.platform

theorem success : Located base (.leave .success) z.cpu ∧ statusWord z.cpu = 0 :=
  ⟨h.result.pc.trans a.launch.link,h.result.returnStatus⟩

#print axioms saved
#print axioms active
#print axioms platform
#print axioms success
end EncoderArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
