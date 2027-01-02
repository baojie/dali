# A single object for all satisfiability tests

Status: rejected because both trials timed out before phase 1.

After building the restricted graph and certificate, try an extra model
with every class and a loop for every role on one object. It might
witness all names at once, but it cannot separate any two. On 14572
and 9724 this added work between the certificate and the first test.
Keep the restricted graph alone until there is a cheaper way to check
the role constraints. See the [trial](../../summary/2027-01-01-functional-collisions.md).
