import ForShor.Extensions.VE2.D4ReceiptData

namespace Shor.VE2.Native.D4.Receipt
section
set_option maxRecDepth 100000

theorem valid1 : book1.valid = true := by decide +kernel
theorem valid2 : book2.valid = true := by decide +kernel
theorem valid5 : book5.valid = true := by decide +kernel

theorem priced : ∀ b ∈ [book1,book2,book5], ∀ x ∈ b.refs, Ref.Exact x := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact Book.exact_refs valid1
  · exact Book.exact_refs valid2
  · exact Book.exact_refs valid5

#print axioms priced
end
end Shor.VE2.Native.D4.Receipt
