import Proofs.BlsG1Affine.X86Context

namespace Crypto.BlsG1Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline

theorem operand_alias {origin : Cpu} (valid : (layout origin).Valid) (dst : Operand) (op : Operand) :
    (dst.area (layout origin)).base = (op.area (layout origin)).base ∨
    (dst.area (layout origin)).Disjoint (op.area (layout origin)) := by
  by_cases eq : dst = op
  · exact .inl (congrArg (fun a => (a.area (layout origin)).base) eq)
  · exact .inr (Operand.disjoint valid eq)

theorem continuation_canonical {base : Val} (c : Invocation base) {s : Cpu} {site : Site} {off : Nat}
    (entry : Entered c.cpu s site off) (member : (site, off) ∈ stages) :
    canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by
  rw [entry.continuation]
  have valid := c.canonicalLink (site, off) member
  change canonical (resume off base) = true at valid
  exact (congrArg (resume off) c.pc).symm ▸ valid

theorem operand_aligned {base : Val} (c : Invocation base) (op : Operand) :
    (op.address (layout c.cpu)).toNat % 8 = 0 := by
  have work : (layout c.cpu).workBase.toNat % 8 = 0 := by
    have available := c.stackAvailable
    change 1208 ≤ _ at available
    have endFrame := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 200 (by omega)
    have valid := c.stackAligned
    change (c.cpu.regs.get .rsp - 200#64).toNat % 8 = 0
    omega
  have aligned : ((layout c.cpu).region op.buffer).base.toNat % 8 = 0 := by
    cases op.buffer
    · exact c.inputAligned
    · exact work
    · exact c.outputAligned
  have offset : op.offset % 8 = 0 := by cases op <;> rename_i i <;> fin_cases i <;> decide
  rw [Operand.address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, aligned, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), offset]

theorem nested_stack_aligned {base : Val} (c : Invocation base) {s : Cpu} {site : Site} {off : Nat}
    (entry : Entered c.cpu s site off) : (s.regs.get .rsp).toNat % 16 = 8 := by
  rw [entry.sp, show (layout c.cpu).workBase = c.cpu.regs.get .rsp - 200#64 from rfl, BitVec.sub_sub]
  change (c.cpu.regs.get .rsp - 208#64).toNat % 16 = 8
  have enough := c.stackAvailable
  change 1208 ≤ _ at enough
  have endFrame := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 208 (by omega)
  have aligned := c.stackAligned
  omega

end Crypto.BlsG1Affine.X86_64
